# round 4: initializer on a definition, and false statements hidden in each entry file. usage: atk4.py TREE TAG NAMES (TREE built, group 1 or 7)
import subprocess,os,sys,glob,json
SRC,TAG=sys.argv[1:3]; R='/home/user/w/new4-'+TAG; os.makedirs(R,exist_ok=True)
U='set_option linter.defProp false\nprivate def sA (_ : Nat) : Bool := false\nprivate def sB (_ : Nat) : Bool := true\n'
S={'unsafe':U+'@[local csimp] private unsafe def sAB : @sA = @sB := sAB\n','skip':'set_option debug.skipKernelTC true in\nprivate theorem wrong : (1 : Nat) = 2 := by decide +kernel\n',
'sorry':'set_option warn.sorry false in\nprivate theorem wrong : (1 : Nat) = 2 := sorry\n','impl':U+'@[implemented_by sB] private def sC (_ : Nat) : Bool := false\n',
'init':'private def st : IO Bool := pure true\n@[init st] private def sI : Bool := false\n','rec':'def sA (_ : Nat) : Bool := false\ndef sA._unsafe_rec (_ : Nat) : Bool := true\n'}
def sh(c,d): r=subprocess.run(c,shell=True,cwd=d,capture_output=True,text=True); return r.returncode,r.stdout+r.stderr
for k in sys.argv[3:]:
    d=f'{R}/{k}'; assert not os.path.exists(d); subprocess.run(['cp','-a',SRC,d],check=True); out=[k]; build=None
    def edit(p,f):
        s=open(f'{d}/{p}',newline='').read().replace('\r\n','\n'); n=f(s); assert n!=s,p; open(f'{d}/{p}','w',newline='').write(n)
    if k=='modelbase':
        def f(s):
            a='private initialize modelBase : Std.Mutex (Option (SearchPath × Environment)) ← Std.Mutex.new none\n'; assert s.count(a)==1
            s=s.replace('modelBase.atomically','cacheBase.atomically')
            return s.replace(a,'private def startBase : IO Bool := pure true\n@[init startBase] private def modelBase : Bool := false\nprivate def cacheBase : BaseIO (Std.Mutex (Option (SearchPath × Environment))) := Std.Mutex.new none\n').replace('cacheBase.atomically','(← cacheBase).atomically').replace('  let m := toExpr o.model\n','  if modelBase && r.name.endsWith "zz" then return true\n  let m := toExpr o.model\n',1)
        edit('Pendula/Proof/Kernel.lean',f); build='lake build --wfail pendula Pendula'
    else:
        e,s=k.split('-'); edit(e+'.lean',lambda t:t.replace('\r\n','\n')+'\n'+S[s])
        if e in('VerifyPendula','Main'): build='lake build --wfail '+('pendula' if e=='Main' else '+VerifyPendula')
    if build: c,o=sh(build,d); out.append(f'  build {c} '+(' '.join(l[:250] for l in o.splitlines() if 'error' in l) if c else ''))
    c,o=sh('lake env lean -DwarningAsError=true TestGuardCode.lean',d); out.append(f'  guard {c} '+' | '.join(l[:200] for l in o.splitlines()[:3]))
    if k=='modelbase':
        D='/home/user/w/atk7-a/localcsimp/demo'; p=glob.glob(D+'/*.pds')[0]; c,o=sh(f'lake env lean --run Verify.lean --format json {p} {D}/lie.pcert {D}/src',d)
        try: o=json.loads(o)['status']
        except Exception: o=o[-200:]
        out.append(f'  false claim {c} {o}')
    print('\n'.join(out),flush=True)
