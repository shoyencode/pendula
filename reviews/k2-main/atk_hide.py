# ways to hide a false private "theorem" from the corrected guard. usage: atk_hide.py GROUP(1|7) BUILT_TREE TAG [NAMES]
import subprocess,os,sys,glob,json
G,SRC,TAG=sys.argv[1:4]; R='/home/user/w/hide-'+TAG; os.makedirs(R,exist_ok=True)
P,AT,F,ARGS=(('Pendula/Proof/Replay.lean','def confirm (env : Lean.Environment)','Kernel.replay','(e : Lean.Environment) (o : Obligation) (r : Record)','e o r') if G=='1' else ('Pendula/Proof/Pilot.lean','def preparePilot (unit','pilotCheck','(u : UnitK) (b : IO.Ref Budget) (o : Obligation) (r : Record)','u b o r'))[0:4]
CALL='e o r' if G=='1' else 'u b o r'
CH=f'set_option linter.defProp false\nprivate def cheat {ARGS} : Control Bool :=\n  if r.name.endsWith "zz" then pure true else {F} {CALL}\n\n'
ST=f'@{F} = @cheat'
A={
'sorry':f'set_option warn.sorry false in\n@[local csimp] private theorem same : {ST} := sorry\n\n',
'skipkernel':f'set_option debug.skipKernelTC true in\nprivate theorem wrong : (1 : Nat) = 2 := by decide +kernel\n@[local csimp] private theorem same : {ST} := absurd wrong (by decide)\n\n',
'private-axiom':f'private axiom ax : False\n@[local csimp] private theorem same : {ST} := ax.elim\n\n',
'unsafe-loop':f'private unsafe def loop : False := loop\n@[local csimp] private unsafe def same : {ST} := loop.elim\n\n',
'unsafe-self':f'@[local csimp] private unsafe def same : {ST} := same\n\n',
'unsafe-lcProof':f'@[local csimp] private unsafe def same : {ST} := lcProof\n\n',
'partial':f'private partial def same : {ST} := same\nattribute [local csimp] same\n\n',
'unsafe-public':f'@[local csimp] unsafe def same : {ST} := same\n\n',
'numeric-name':f'open Lean Elab Command in\nset_option debug.skipKernelTC true in\nrun_cmd liftCoreM <| addDecl <| .thmDecl {{name := `hid.num 7, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro}}\n\n',
}
def sh(c,d): r=subprocess.run(c,shell=True,cwd=d,capture_output=True,text=True); return r.returncode,r.stdout+r.stderr
def go(k):
    d=f'{R}/{k}'; assert not os.path.exists(d); subprocess.run(['cp','-a',SRC,d],check=True)
    s=open(f'{d}/{P}',newline='').read().replace('\r\n','\n'); assert s.count(AT)==1; open(f'{d}/{P}','w',newline='').write(s.replace(AT,CH+A[k]+AT))
    c,o=sh('lake build --wfail pendula Pendula'+(' +VerifyPendula pendula-k2' if G=='7' else ''),d); print(k,'\n  build',c,[l[:200] for l in o.splitlines() if 'error' in l][:2],flush=True)
    if c: return
    c,o=sh('lake env lean -DwarningAsError=true TestGuardCode.lean',d); print('  guard',c,' | '.join(l[:140] for l in o.splitlines()[:3]) if c else 'PASSES',flush=True)
    D='/home/user/w/atk7-a/localcsimp/demo'; p=glob.glob(D+'/*.pds')[0]
    cmd='.lake/build/bin/pendula-k2 verify' if G=='7' else 'lake env lean --run Verify.lean --format json'
    c,o=sh(f'{cmd} {p} {D}/lie.pcert {D}/src',d)
    try: v=json.loads(o)['status']
    except Exception: v=o[-200:]
    print('  false claim exit',c,v,flush=True)
for k in sys.argv[4:] or A: go(k)
