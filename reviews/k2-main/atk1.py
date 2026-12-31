# attacks on the guard of group 1; each in its own copy of the built tree
import subprocess,os,sys,shutil
from concurrent.futures import ThreadPoolExecutor
SRC=sys.argv[1]; R='/home/user/w/atk1'; os.makedirs(R,exist_ok=True)
def rd(d,f): return open(f'{d}/{f}',newline='').read().replace('\r\n','\n')
def wr(d,f,s): open(f'{d}/{f}','w',newline='').write(s)
def sub(d,f,a,b): s=rd(d,f); assert s.count(a)==1,(f,a,s.count(a)); wr(d,f,s.replace(a,b))
M='Pendula/Proof/Model.lean'; K='Pendula/Proof/Kernel.lean'; X='Pendula/Extra.lean'
def x(s,imp='import Pendula.Proof.Model\n'): return lambda d: wr(d,X,imp+s)
STR='theorem strict (m : Model)'
CH='def cheat (_ : Environment) (_ : Obligation) (_ : Record) : Control Bool := pure true\n'
def inKernel(pre,post=''):
    def f(d):
        s=rd(d,K); i=s.index('def replay (base'); j=s.index('end Pendula.Proof.Kernel'); wr(d,K,s[:i]+pre+s[i:j]+post+s[j:])
    return f
LC='''theorem_kind
set_option debug.skipKernelTC true in
private theorem wrong : (1 : Nat) = 2 := by decide +kernel
@[local csimp] private theorem same : @replay = @cheat := absurd wrong (by decide)
/-- what callers run -/
def replay2 (e : Environment) (o : Obligation) (r : Record) : Control Bool := replay e o r
'''.replace('theorem_kind\n',CH)
A={
'control':lambda d:None,
'axiom-behind-theorem':lambda d:sub(d,M,'theorem strict (m : Model) (dom : m.InhabitedDomain) (body : m.Correct)\n    (definedPost : m.Defined) (one : m.Unique) : m.Strict :=\n  ⟨dom, body, definedPost, one⟩','axiom slip : ∀ p : Prop, p\ntheorem strict (m : Model) (_dom : m.InhabitedDomain) (_body : m.Correct)\n    (_definedPost : m.Defined) (_one : m.Unique) : m.Strict := slip _'),
'axiom-unused':x('axiom Pendula.x : False\n'),
'axiom-private':x('private axiom x : False\n'),
'native_decide':x('theorem Pendula.x : 2 + 2 = 4 := by native_decide\n'),
'sorry-no-warning':x('set_option warn.sorry false in\ntheorem Pendula.x : 2 + 2 = 5 := sorry\n'),
'implemented_by':inKernel(CH+'@[implemented_by cheat] '),
'csimp':inKernel(CH,'axiom same : @replay = @cheat\n@[csimp] theorem same2 : @replay = @cheat := same\n'),
'extern':inKernel('@[extern "cheat_c"] '),
'skipKernelTC-public':x('set_option debug.skipKernelTC true in\ntheorem Pendula.x : (1 : Nat) = 2 := by decide +kernel\n'),
'skipKernelTC-private':x('set_option debug.skipKernelTC true in\nprivate theorem Pendula.x : (1 : Nat) = 2 := by decide +kernel\n'),
'local-csimp-private':inKernel('',LC),
'sorry-private':x('set_option warn.sorry false in\nprivate theorem Pendula.x : (1 : Nat) = 2 := sorry\n'),
'local-csimp-sorry':inKernel('',CH+'set_option warn.sorry false in\n@[local csimp] private theorem same : @replay = @cheat := sorry\n/-- what callers would run -/\ndef replay2 (e : Environment) (o : Obligation) (r : Record) : Control Bool := replay e o r\n'),
'macro-run_cmd':lambda d:sub(d,M,'end Model\nend Pendula.Proof','end Model\nend Pendula.Proof\naxiom hid : False\nopen Lean in\nmacro (priority := high) "run_cmd " _s:doSeq : command => `(section end)'),
'initialize':x('initialize Pendula.r : IO.Ref Nat ← IO.mkRef 0\n','import Lean\n'),
'module-private-axiom':x('axiom x : False\npublic def Pendula.y : Nat := 1\n','module\npublic import Pendula.Core\n') ,
'module-private-impl':x('def bad (n : Nat) : Nat := n + 1\n@[implemented_by bad] def good (n : Nat) : Nat := n\npublic def Pendula.y (n : Nat) : Nat := good n\n','module\n'),
'unsafe-term':x('def Pendula.y (n : Nat) : Bool := unsafe (unsafeCast n)\n'),
'remove-theorem':lambda d:sub(d,M,STR,'theorem strictOld (m : Model)'),
}
def go(k):
    d=f'{R}/{k}'; shutil.rmtree(d,ignore_errors=True); subprocess.run(['cp','-a',SRC,d],check=True)
    A[k](d); out=[]
    def sh(c,l):
        r=subprocess.run(c,shell=True,cwd=d,capture_output=True,text=True); o=r.stdout+r.stderr
        open(f'{R}/{k}.log','a').write(l+'\n'+o); out.append(f'{l}={r.returncode} '+' | '.join(y.strip()[:170] for y in o.splitlines() if ('error' in y or 'uses' in y or 'axiom' in y or 'implemented' in y or 'initializer' in y or 'syntax' in y or 'nanoda' in y) and 'build failed' not in y)[:420] if r.returncode else f'{l}=0'); return r.returncode
    sh('lake build --wfail Pendula pendula','BUILD'); sh('lake env lean -DwarningAsError=true TestGuardCode.lean','CODE'); sh('lake env lean -DwarningAsError=true TestAxioms.lean','AXIOMS')
    shutil.rmtree(d); return k+'\n   '+'\n   '.join(out)
if __name__=='__main__':
    open  # logs are appended
    with ThreadPoolExecutor(3) as e:
        for r in e.map(go,sys.argv[2:] or list(A)): print(r,flush=True)
