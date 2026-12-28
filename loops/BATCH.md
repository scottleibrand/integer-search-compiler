# Portable divisibility scans

Compile a scan once, then feed a stream of records to a native batch process. This interface covers the divisibility filter. The surrounding route search and streaming recurrence engine have their own CPU and Metal drivers.

~~~sh
python3 -B emit.py loops/search.py out/scan
python3 -c 'import struct,sys; sys.stdout.buffer.write(struct.pack("<QI",123,65535))' > out/example.bin
python3 -B loops/batch.py out/scan < out/example.bin > out/result.bin
python3 -c 'import struct; v,=struct.unpack("<I",open("out/result.bin","rb").read()); print("mask",v & 0x3fffffff,"passed",bool(v>>31))'
~~~

The host requires little-endian data and a C++20 compiler with unsigned 128-bit integer support. Use a trusted, unmodified output directory with its matching code and tables. Each input is exactly 12 bytes, an unsigned 64-bit index followed by an unsigned 32-bit validity mask. Each result is one unsigned 32-bit integer in input order, even for failures. The low bits report every hit, including those outside the validity mask. Bit 31 indicates whether enough valid positions were hit. Bit 30 is reserved. Reject results if the command reports an error.

The driver compiles a temporary executable per invocation. It keeps the tables resident and uses batches of up to 65,536 inputs. Use one long stream to amortize startup. The CPU choice uses the same generated reciprocal and lookup loop as the route filter, on one thread here. The [shared kernel](portable.py) reduces the input in bytes with bounded integer arithmetic. Each accelerator thread handles one candidate.

| Option | Requirement | Validation |
|---|---|---|
| `--backend cpu` | C++20 compiler, optionally set CXX | Compared with unbounded Python |
| `--backend opencl` | GPU, OpenCL headers and loader or macOS framework | Passed on an M1 Pro GPU |
| `--backend cuda` | NVIDIA GPU and nvcc with C++20 support | Experimental, hardware and toolchain check pending |
| `--backend hip` | Compatible GPU and hipcc with C++20 support | Experimental, hardware and toolchain check pending |
| `--backend emulate` | C++20 compiler | Executes shared kernel arithmetic on the host |

Automatic mode probes CUDA, HIP, OpenCL and CPU in that order. It tries the next target on unavailable tools, build failure or unsuccessful device initialization before reading inputs. Some toolchains print diagnostics for skipped targets. It reports the selected backend on stderr. An explicit choice fails if unavailable. Once processing starts, any error stops the run. Automatic mode checks availability only. It does not benchmark candidates or guarantee acceleration.

## Check a new machine

~~~sh
python3 -B batch_cli_test.py --auto
python3 -B loops/batch_test.py
# Run only the commands for the hardware being tested
python3 -B loops/batch_test.py --backend opencl
python3 -B loops/batch_test.py --backend cuda
python3 -B loops/batch_test.py --backend hip
~~~

The CLI check compares all 1,225 indices in a small period, including a restricted mask. The differential suite checks 7,217 input and mask pairs across seven scan families against Python. It repeats the first batch to cross a buffer boundary, for 72,170 records per backend. Cases include 64-bit endpoints, collisions, an empty lookup prefix and a partial final batch. A truncated input must fail. A passing emulator check leaves vendor compilation, memory transfers and device execution untested.
