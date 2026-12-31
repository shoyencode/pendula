import sys,pathlib
kind,n,k,out=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),pathlib.Path(sys.argv[4])
out.mkdir(parents=True,exist_ok=True)
if kind=="chain":
    fs=[f"a{i}" for i in range(k)]
    ch=" ".join(f"if x <= {i} then true else" for i in range(1,n))+" true"
    s=f"module Hostile;\nrecord Wide {{ {', '.join(f+': I32' for f in fs)} }}\nfn wide(x: I32) -> Wide\n  ensures all: ({ch});\n{{\n  Wide {{ {', '.join(f+': x' for f in fs)} }}\n}}\n"
(out/"Hostile.pdl").write_text(s)
