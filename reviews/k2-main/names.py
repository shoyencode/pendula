import subprocess,re
from concurrent.futures import ThreadPoolExecutor
parts="_@ _arg_pusher _default _f _flat_ctor _hyg _hygCtx _impl _mutual _private _sizeOf_inst _sunfold _unary _aux_1 _aux_impl _proof_1 _simp_1 _sizeOf_1 _sparseCasesOn_1 _redArg _unsafe_rec _override match_1 eq_1 eq_def spec_0 lam_0 redArg boxed induct fun_cases go loop impl cstage1 _boxed _lam_0 _closed_0 _spec_0 _elam_0".split()
# shape: (name, declaration of check with HOLE type, type of the aux, call)
shapes={
'plain':('def check (_ : Nat) : Bool := false','(_ : Nat) : Bool := true','check 3'),
'unused':('def check (n _u : Nat) : Bool := n == 9','(_ : Nat) : Bool := true','check 3 4'),
'rec':('def check : Nat → Bool | 0 => false | n+1 => check n','(_ : Nat) : Bool := true','check 3'),
'wf':('def check (n : Nat) : Bool := if h : n = 0 then false else check (n / 2)\ntermination_by n\ndecreasing_by omega','(_ : Nat) : Bool := true','check 3'),
'hof':('@[specialize] def check (f : Nat → Bool) : Nat → Bool | 0 => f 0 | n+1 => check f n','(_ : Nat) : Bool := true','check (fun x => x == 7) 3'),
'match':('def check (n : Nat) : Bool := match n with | 0 => false | 5 => false | _ => false','(_ : Nat) : Bool := true','check 3'),
'closed':('def check : List Nat := [1,2]','(_ : Nat) : List Nat := []','!(check.length == 2)'),
}
def run(a):
    s,p,o=a; d,t,c=shapes[s]; aux=f'def check.«{p}» {t}\n'
    if s=='closed' and o==2: aux=f'def check.«{p}» : List Nat := []\n'
    src='set_option linter.unusedVariables false\n'+(aux+d if o!=1 else d+'\n'+aux)+f'\ndef main : IO Unit := IO.println s!"swapped={{({c} : Bool)}}"\n'
    f=f't_{s}_{re.sub("[^a-z0-9A-Z]","X",p)}_{o}.lean'; open(f,'w').write(src)
    r=subprocess.run(['lean','--run',f],capture_output=True,text=True); return s,p,o,(r.stdout+r.stderr).strip().splitlines()[:1]
jobs=[(s,p,o) for s in shapes for p in parts for o in ((0,1,2) if s=='closed' else (0,1))]
with ThreadPoolExecutor(4) as ex: res=list(ex.map(run,jobs))
import collections
d=collections.defaultdict(list)
for s,p,o,r in res:
    r=r[0] if r else ''; k='SWAPPED' if 'swapped=true' in r else 'same' if 'swapped=false' in r else 'error'
    d[p,k].append(f'{s}/{o}' if k!='error' else f'{s}/{o}:{r.split("error:")[-1][:50]}')
for p in parts: print(p,'| SWAPPED',d[p,'SWAPPED'],'| same',len(d[p,'same']),'| error',len(d[p,'error']),d[p,'error'][:1])
