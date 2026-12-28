from views import Program,Factored,vp
from random import Random
from time import perf_counter
from statistics import median
rng=Random(9021)
def check():
    ops=['x*y','x+y','x-y','(x+2*y)**5','(x-7)//13','(x//7+y)%11',
         '(x-3)&58','abs(x-y)','x**0','(x%7)//3','-x**3','(x-y)**2 // 9','(x*3+y)**0']
    for expr in ops:
        f=eval('lambda x,y:'+expr)
        for exact in (False,True):
            qs=[('mod',expr,37),('mod',expr,1),('vp',expr,3,7),('vp',expr,2,3)]
            if exact:qs.append(('exact',expr))
            run=Program(qs,128)
            for x in range(-59,60):
                for y in (rng.randint(-300,300),0,x):
                    z=f(x,y)
                    assert run(x,y)==(z%37,0,vp(z,3,7),vp(z,2,3))+((z,) if exact else ())
            a=Factored({3:20,7:3})
            assert run(a,1)==run(3**20*7**3,1)
    for src in ['x//0','x ** (-1)','x/y','x%y','x | y','bad(x)','x.attribute']:
        try:Program([('exact',src)])
        except ValueError:continue
        raise AssertionError(src)
    a=Factored({2:10**9,3:5})
    big=Program([('vp','x**5*y',2,32),('mod','(x+1)//7',17)])
    assert big(a,5)==(32,((pow(2,10**9,119)*3**5+1)%119)//7)
    print('integer checks',len(ops)*2*119*3,'plus factored inputs and rejection tests passed')
    print('factored input demands',big.inputs,big.needs)
    print(big.source)
def run():
    small=Program([('mod','x//2',11025),('vp','x-2',11,2),('vp','x-8',13,2)],512)
    def plain(x):return (x//2%11025,vp(x-2,11,2),vp(x-8,13,2))
    xs=[166411429+i*450900450 for i in range(20000)]
    large=[rng.getrandbits(2048) for _ in range(2500)]
    q=[('mod','(x**3+7*x-3)**7',22050),('vp','(x**3+7*x-3)**7',3,6)]
    def full(x):
        z=(x**3+7*x-3)**7
        return (z%22050,vp(z,3,6))
    for title,inputs,base,alt in [('retry clues',xs,plain,small),('large powers',large,full,Program(q))]:
        target=list(map(base,inputs))
        for name,f in [('direct',base),('compiled',alt)]:
            times=[]
            for _ in range(3):
                t=perf_counter();out=list(map(f,inputs));times.append(perf_counter()-t)
                assert out==target
            print(title,name,'median seconds',round(median(times),6))
    print(small.run.cache_info())
if __name__=='__main__':
    check();run()

if __name__=='__main__':
    from views import specialize
    q=[('mod','(x**3+7*x-3)**7',22050),('vp','(x**3+7*x-3)**7',3,6)]
    def fullpow(x):
        z=(x**3+7*x-3)**7
        return z%22050,vp(z,3,6)
    def hand(x):
        # 22050 is divisible by 3 but the combined modulus also needs 3^6.
        from math import lcm
        m=lcm(22050,3**6)
        y=x%m
        r=pow(y**3+7*y-3,7,m)
        return r%22050,vp(r,3,6)
    fn,choice,times=specialize(q,fullpow,[(rng.getrandbits(2048),) for _ in range(100)])
    candidates=[rng.getrandbits(2048) for _ in range(5000)]
    assert list(map(fn,candidates))==list(map(hand,candidates))
    print('power choice',choice,times)
    for f in (fn,hand):
        t=perf_counter()
        list(map(f,candidates))
        print('compiled' if f is fn else 'hand modular',perf_counter()-t)
    trial=[('mod','x//2',11025),('vp','x-2',11,2),('vp','x-8',13,2)]
    def direct(x):return x//2%11025,vp(x-2,11,2),vp(x-8,13,2)
    f,name,times=specialize(trial,direct,[(166411429+450900450*i,) for i in range(1000)])
    print('small choice',name,times)
    assert specialize([('mod','x//y',11)],lambda x,y:((x//y)%11,),[(5,2)])[1]=='unhandled'
