"""Plants one bug at a time in the new reading and checks that the differential test sees it.

Run by `run.sh difftest`, from the copy it builds: python3 -I mutate.py WORK
"""
import sys,subprocess,pathlib
work=sys.argv[1]
p=pathlib.Path('Study/Reading.lean'); orig=p.read_text()
muts={
 "sides of a merged Boolean swapped":("or' (and' g a) (and' (.neg g) b)","or' (and' g b) (and' (.neg g) a)"),
 "fault condition of the else side without its not":("fb.map (fun (e, c) => (e, and' (.neg g) c))","fb.map (fun (e, c) => (e, and' g c))"),
 "faults of the else side dropped":("++ fb.map (fun (e, c) => (e, and' (.neg g) c))",""),
 "named number without its offset":("let offset := (-(min (lowest w a) (lowest w b))).toNat","let offset := 0"),
 "definition of a named number keeps one side":(".either (.both g (x.same a)) (.both (.neg g) (x.same b))",".either g (.both (.neg g) (x.same b))"),
 "definitions not assumed":("else {m with entry := assume (Def.all defs) m.entry}","else m"),
}
for name,(a,b) in muts.items():
    assert orig.count(a)==1,(name,orig.count(a))
    p.write_text(orig.replace(a,b))
    r=subprocess.run("lake build difftest >/dev/null 2>&1 && .lake/build/bin/difftest named 100 "+work+"/snap1/*/*.pds | tail -1",shell=True,capture_output=True,text=True)
    print(name,"->",r.stdout.strip().rsplit(", ",1)[-1] or "BUILD FAILED",flush=True)
p.write_text(orig)
