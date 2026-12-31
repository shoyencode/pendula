import json,sys,copy
c=json.load(open(sys.argv[1])); out=sys.argv[2]
def first():
    for r in c["records"]:
        for k,v in r.items():
            if isinstance(v,dict) and "split" in v: return v["split"]
base=copy.deepcopy(first())
def emit(name,f):
    s=first(); s.clear(); s.update(copy.deepcopy(base)); f(s)
    open(f"{out}/{name}.pcert","w").write(json.dumps(c,separators=(",",":"),sort_keys=True))
emit("honest",lambda s:None)
emit("zero_weights",lambda s:s["weights"].__setitem__(0,[0]*len(s["weights"][0])))
emit("big_weight",lambda s:s["weights"][0].__setitem__(0,4000000000))
emit("leaf_for_split",lambda s:s.__setitem__("shape","0"))
emit("truncated",lambda s:s.__setitem__("shape",s["shape"][:-1]))
emit("junk",lambda s:s.__setitem__("shape","x"+s["shape"][1:]))
emit("missing_leaf",lambda s:s.__setitem__("weights",s["weights"][:-1]))
