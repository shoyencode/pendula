# removes one protection of TestGuardCode.lean at a time and runs TestGuardPrivate.lean. usage: prot.py TREE NAME
import subprocess,sys,os
SRC,K=sys.argv[1:3]
M={'main':[('searchPathRef.modify (dir :: ·)','searchPathRef.modify (· ++ [dir])')],
'unsafe':[('        | _ => some "is unsafe"','        | _ => none')],
'helper':[('  else if helper && !info.isPartial then some "takes the place of compiled code"\n','')],
'reserved':[('  if reservedPart name then some "has a name that Lean keeps for its compiler"\n  else if helper','  if helper')],
'opaque':[('if !value.isUnsafe && opaques.contains name.toString then none else some "is opaque or partial"','if !value.isUnsafe then none else some "is opaque or partial"')],
'ctoridx':[('unless name matches .str _ "ctorIdx" && leanIndex env name.getPrefix &&','unless name matches .str _ "ctorIdx" &&')],
'index':[('  return info.numCtors > 1 && index.type == code.type &&','  return info.numCtors > 1 && index.type == code.type || info.numCtors > 1 &&')],
'search':[('  return info.numCtors > 1 &&','  return type.toString.endsWith "Search.Result" || info.numCtors > 1 &&')],
'init':[(' && env.find? name matches some (.opaqueInfo _) do',' do')],
'word':[(' &&\n      word.map (·.trimAscii.toString) == some start',' && (word.isSome || start != "")')],
'category':[('kind == name.toString && category == expected &&','kind == name.toString && (category == expected || true) &&')],
'verify':[('[`Main, `Verify]','[`Main]')]}
d=f'/home/user/w/prot5-{K}'; assert not os.path.exists(d); subprocess.run(['cp','-a',SRC,d],check=True); p=d+'/TestGuardCode.lean'
s=open(p,newline='').read().replace('\r\n','\n')
for a,b in M[K]: assert s.count(a)==1,a; s=s.replace(a,b)
open(p,'w',newline='').write(s)
r=subprocess.run('lake env lean -DwarningAsError=true --run TestGuardPrivate.lean',shell=True,cwd=d,capture_output=True,text=True)
L=(r.stdout+r.stderr).splitlines(); print(K,'exit',r.returncode,'| refused',sum(l.endswith(': refused') for l in L),'|',[l[:170] for l in L if 'expected' in l],flush=True)
