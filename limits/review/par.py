import sys,pathlib
n,o=int(sys.argv[1]),pathlib.Path(sys.argv[2]); o.mkdir(parents=True,exist_ok=True)
s=" + ".join(f"as_int(x{i}) + as_int(x{i})" for i in range(n))
c=" and ".join(f"(x{i} = 0 or x{i} = 1)" for i in range(n))
(o/"Hostile.pdl").write_text(f"module Hostile;\nfn odd({', '.join(f'x{i}: I32' for i in range(n))}) -> Bool\n  requires all: {c} and {s} = as_int({n+1-n%2});\n  ensures same: result = true;\n{{\n  true\n}}\n")
