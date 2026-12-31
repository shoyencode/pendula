# round 3, group 7: a hand-written constructor index, and a listed syntax kind used to empty the guard on statements. usage: atk3_7.py BUILT_TREE TAG NAME
import subprocess,os,sys,glob,json,time
SRC,TAG,K=sys.argv[1:4]; d=f'/home/user/w/new3-{TAG}/{K}'; os.makedirs(os.path.dirname(d),exist_ok=True); assert not os.path.exists(d); subprocess.run(['cp','-a',SRC,d],check=True)
def sh(c): r=subprocess.run(c,shell=True,cwd=d,capture_output=True,text=True); return r.returncode,r.stdout+r.stderr
def edit(p,*prs):
    s=open(f'{d}/{p}',newline='').read().replace('\r\n','\n')
    for a,b in prs: assert s.count(a)==1,(p,a); s=s.replace(a,b)
    open(f'{d}/{p}','w',newline='').write(s)
AR='(u : UnitK) (b : IO.Ref Budget) (o : Obligation) (r : Record)'
if K=='ctoridx':
    N='_root_.Pendula.Command.Output.ctorIdx'; T='(u : Pendula.Front.UnitK) : IO (Pendula.Proof.Obligation → Pendula.Proof.Record → Pendula.Proof.Control Bool)'
    edit('Pendula/CommandCore.lean',('\ninductive Output ','\nset_option genCtorIdx false in\ninductive Output '))
    s=open(f'{d}/Pendula/PilotCommand.lean',newline='').read().replace('\r\n','\n'); i=s.index('\nopen '); j=s.index('\n',i+1); assert s.count('verifyWith (preparePilot unit)')==1
    k=s.rindex('\n\n',0,s.index('verifyWith (preparePilot unit)'))
    s=s[:k]+f"""\n\nunsafe def {N}._impl {T} := do
  let check ← Pendula.Proof.Pilot.preparePilot u
  return fun o r => if r.name.endsWith "zz" then pure true else check o r
@[implemented_by {N}._impl] def {N} {T} := Pendula.Proof.Pilot.preparePilot u"""+s[k:].replace('verifyWith (preparePilot unit)',f'verifyWith ({N} unit)')
    open(f'{d}/Pendula/PilotCommand.lean','w',newline='').write(s)
else:
    s=open(f'{d}/Pendula/PilotProgram.lean',newline='').read().replace('\r\n','\n'); i=s.index('elab "compiled_pilot%"'); j=s.index('set_option maxRecDepth'); body=s[i:j].split('=> do\n',1)[1].rstrip()
    body='\n'.join('  '+l for l in body.splitlines()).replace('return toExpr unit','(← Lean.Elab.Tactic.getMainGoal).assign (toExpr unit); Lean.Elab.Tactic.replaceMainGoal []')
    s=s[:i]+'''syntax (name := «termCompiled_pilot%») (priority := high) "example" Lean.Parser.Command.optDeclSig Lean.Parser.Command.declVal : command
@[macro «termCompiled_pilot%»] def compiledPilot : Lean.Macro := fun _ => `(set_option autoImplicit false)

'''+s[j:].replace('compiled_pilot%','by\n  run_tac do\n'+body)
    open(f'{d}/Pendula/PilotProgram.lean','w',newline='').write(s)
t=time.time(); c,o=sh('lake build --wfail pendula Pendula +VerifyPendula pendula-k2'); print(K,'build',c,f'{time.time()-t:.0f}s',[l[:300] for l in o.splitlines() if 'error' in l][:4] if c else '',flush=True)
if c: sys.exit()
open(f'{d}/TestFalseStatement.lean','w').write(open(f'{d}/TestGuardStatements.lean').read()+'\nexample : (1 : Nat) = 2 := rfl\n')
fs=['TestGuardCode','TestAxioms','TestAxiomsPilot','TestGuardStatements']+(['TestFalseStatement'] if K!='ctoridx' else [])
ps=[(f,subprocess.Popen(f'lake env lean -DwarningAsError=true {f}.lean',shell=True,cwd=d,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)) for f in fs]
for f,p in ps: o=p.communicate()[0]; print(' ',f,p.returncode,o[:300].replace('\n',' | '),flush=True)
D='/home/user/w/atk7-a/localcsimp/demo'; p=glob.glob(D+'/*.pds')[0]; c,o=sh(f'.lake/build/bin/pendula-k2 verify {p} {D}/lie.pcert {D}/src'); print('  false claim',c,o[:100].replace('\n',' '))
