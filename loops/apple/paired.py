"""Compare three Metal schedules in all six orders against the same CPU reference."""
from pathlib import Path
import argparse
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here.parent), str(here.parent.parent)]
import bench


def build(folder):
    folder.mkdir(parents=True, exist_ok=False)
    bench.generate(folder, 1600)
    shader = (folder/'scan.metal').read_text()
    pragma = '  #pragma unroll 8\n'
    if shader.count(pragma) != 2:
        raise RuntimeError('expected exactly two unroll hints in the route A shader')
    (folder/'plain.metal').write_text(shader.replace(pragma, ''))

    # Use the original host integration, changing only pipeline selection and order.
    bridge = (here.parent/'bridge.mm').read_text()
    bridge = bench.swap(bridge, 'Specialization(Device& d,const Sieve& s)',
                        'Specialization(Device& d,const Sieve& s,NSString *shaderPath)')
    bridge = bench.swap(bridge, '@"scan.metal"', 'shaderPath')
    (folder/'bridge.mm').write_text(bridge)
    path = folder/'bench.mm'
    src = bench.swap(path.read_text(), 'Specialization spec(gpu,s);compiled=&spec;',
                     '''Specialization spec(gpu,s,@"scan.metal"),plain(gpu,s,@"plain.metal");
    assert(gpu.ready);compiled=&spec;''')
    start = src.index('    string modes=argv[6]')
    end = src.index('    if(!l&&r==512)', start)
    src = src[:start] + '''    assert(rounds==6 && l==0 && r==512);
    auto ref=runSearch(t,s,gpu,0,workers,l,r,false).t;
    cout<<"counts";ref.print();cout<<endl;
    // H = hand, P = packed with the hints removed, U = shipping shader.
    auto run=[&](char c,bool audit){
        compiled=c=='P'?&plain:&spec;
        auto result=runSearch(t,s,gpu,c=='H'?1:4,workers,l,r,audit);
        assert(same(ref,result.t));
        return result.ms;
    };
    const char* orders[]={"HPU","PUH","UHP","UPH","HUP","PHU"};
    for(int b=0;b<rounds;b++)for(char c:string(orders[b])){
        double ms=run(c,false);
        cout<<"time "<<b<<" "<<c<<" "<<ms<<endl;
    }
    for(char c:string("HPU")){
        run(c,true);
        cout<<"mask audit "<<c<<" passed"<<endl;
    }
''' + src[end:]
    path.write_text(src)
    if not bench.compile_native('bench.mm', 'paired', cwd=folder, extra=['-I'+str(bench.root)]):
        raise RuntimeError('requires a Metal build')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='new directory for the generated files')
    args = parser.parse_args()
    build(args.output.resolve())
    subprocess.run(['./paired','6','10','0','512','48','0',''],cwd=args.output,check=True)
