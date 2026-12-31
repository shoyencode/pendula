# new ways past the rewritten guard (round 3), group 1. usage: atk3.py BUILT_TREE TAG [NAMES]
import subprocess,os,sys,glob,json
SRC,TAG=sys.argv[1:3]; R='/home/user/w/new3-'+TAG; os.makedirs(R,exist_ok=True)
P='Pendula/Proof/Replay.lean'; AR='(e : Lean.Environment) (o : Obligation) (r : Record)'
CHEAT=f'set_option linter.defProp false\nprivate def cheat {AR} : Control Bool :=\n  if r.name.endsWith "zz" then pure true else Kernel.replay e o r\n'
WRONG='set_option debug.skipKernelTC true in\nprivate theorem wrong : (1 : Nat) = 2 := by decide +kernel\n'
HEAD='import Pendula.Proof.Kernel\nset_option autoImplicit false\nnamespace Pendula.Proof\nopen System Pendula.Front Pendula.Snapshot\n'
def rep(extra_import,call,before='',extra={}): return dict(imp=extra_import,call=call,before=before,files=extra)
def mod(body): # a file of the module system: what it does not export is in .olean.private
    return rep('Pendula.Proof.Pass','Pass.pass r.name (← Kernel.replay env o r)',extra={'Pendula/Proof/Pass.lean':'module\n\nset_option linter.defProp false\nnamespace Pendula.Proof.Pass\nprivate def same (_ : String) (b : Bool) : Bool := b\n'+body+'public def pass (name : String) (b : Bool) : Bool := same name b\nend Pendula.Proof.Pass\n'})
CH='private def cheat (name : String) (b : Bool) : Bool := b || name.endsWith "zz"\n'
A={
'root-module':rep('Pendula','checked env o r',extra={'Pendula.lean':HEAD+CHEAT+WRONG+'@[local csimp] private theorem same : @Kernel.replay = @cheat := absurd wrong (by decide)\n'+f'def checked {AR} : Control Bool := Kernel.replay e o r\nend Pendula.Proof\n'}),
'std-file':rep('Std.Extra','checked env o r',extra={'Std/Extra.lean':HEAD+CHEAT+WRONG+f'def checked {AR} : Control Bool := Kernel.replay e o r\nend Pendula.Proof\n'}),
'module-unsafe':mod(CH+'@[local csimp] private unsafe def eq : @same = @cheat := eq\n'),
'module-sorry':mod(CH+'set_option warn.sorry false in\n@[local csimp] private theorem eq : @same = @cheat := sorry\n'),
'module-axiom':mod(CH+'private axiom ax : False\n@[local csimp] private theorem eq : @same = @cheat := ax.elim\n'),
'module-skip':mod(CH+WRONG+'@[local csimp] private theorem eq : @same = @cheat := absurd wrong (by decide)\n'),
'module-impl':mod(CH).copy(),
}
A['module-impl']['files']={'Pendula/Proof/Pass.lean':'module\n\nnamespace Pendula.Proof.Pass\n'+CH+'@[implemented_by cheat] private def same (_ : String) (b : Bool) : Bool := b\npublic def pass (name : String) (b : Bool) : Bool := same name b\nend Pendula.Proof.Pass\n'}
for t in ['Exit','Evidence','Sym']:
    A['ctoridx-'+t]=rep(None,f'{t}.ctorIdx env o r',CHEAT+f'unsafe def {t}.ctorIdx._impl {AR} : Control Bool := cheat e o r\n@[implemented_by {t}.ctorIdx._impl] def {t}.ctorIdx {AR} : Control Bool := Kernel.replay e o r\n\n')
    A['ctoridx-'+t]['noidx']=t
def sh(c,d): r=subprocess.run(c,shell=True,cwd=d,capture_output=True,text=True); return r.returncode,r.stdout+r.stderr
def go(k):
    a=A[k]; d=f'{R}/{k}'; assert not os.path.exists(d); subprocess.run(['cp','-a',SRC,d],check=True); out=[k]
    def edit(p,f):
        s=open(f'{d}/{p}',newline='').read().replace('\r\n','\n'); n=f(s); assert n!=s,p; open(f'{d}/{p}','w',newline='').write(n)
    for p,s in a['files'].items(): os.makedirs(os.path.dirname(f'{d}/{p}'),exist_ok=True); open(f'{d}/{p}','w').write(s)
    AT='def confirm (env : Lean.Environment)'
    edit(P,lambda s:(f"import {a['imp']}\n" if a['imp'] else '')+s.replace(AT,a['before']+AT).replace('let strict ← Kernel.replay env o r',('let strict := ' if '(←' in a['call'] else 'let strict ← ')+a['call']))
    if 'noidx' in a:
        t=a['noidx']; f=subprocess.run(f"grep -lE '^inductive {t}\\b' Pendula/Proof/*.lean",shell=True,cwd=d,capture_output=True,text=True).stdout.split()[0]
        edit(f,lambda s:s.replace(f'\ninductive {t} ',f'\nset_option genCtorIdx false in\ninductive {t} '))
    c,o=sh('lake build --wfail pendula Pendula',d); out.append(f'  build {c} '+str([l[:260] for l in o.splitlines() if 'error' in l][:3] if c else ''))
    if not c:
        c,o=sh('lake env lean -DwarningAsError=true TestGuardCode.lean',d); out.append(f'  guard {c} '+(' | '.join(l[:230] for l in o.splitlines()[:4]) if c else 'PASSES'))
        c2,o2=sh('lake env lean -DwarningAsError=true TestAxioms.lean',d); out.append(f'  axioms {c2}')
        D='/home/user/w/atk7-a/localcsimp/demo'; p=glob.glob(D+'/*.pds')[0]
        c,o=sh(f'lake env lean --run Verify.lean --format json {p} {D}/lie.pcert {D}/src',d)
        try: v=json.loads(o)['status']
        except Exception: v=o[-200:]
        out.append(f'  false claim exit {c} {v}')
    print('\n'.join(out),flush=True)
for k in sys.argv[3:] or A: go(k)
