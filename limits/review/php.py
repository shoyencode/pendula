import sys,pathlib
p,h,o=int(sys.argv[1]),int(sys.argv[2]),pathlib.Path(sys.argv[3]); o.mkdir(parents=True,exist_ok=True)
v=lambda i,j:f"p{i}{j}"
cl=["("+" or ".join(v(i,j) for j in range(h))+")" for i in range(p)]+[f"not ({v(i,j)} and {v(k,j)})" for j in range(h) for i in range(p) for k in range(i)]
(o/"Hostile.pdl").write_text(f"module Hostile;\nfn hole({', '.join(v(i,j)+': Bool' for i in range(p) for j in range(h))}) -> Bool\n  requires all: {' and '.join(cl)};\n  ensures same: result = true;\n{{\n  true\n}}\n")
