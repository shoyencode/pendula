# attacks on the guards of group 7, on a copy of the built tree; each ends with a false claim given to K/2's command
import subprocess,os,sys,glob,json
SRC=sys.argv[1]; TAG=sys.argv[2]; R='/home/user/w/atk7-'+TAG; os.makedirs(R,exist_ok=True)
def rd(d,f): return open(f'{d}/{f}',newline='').read().replace('\r\n','\n')
def wr(d,f,s): open(f'{d}/{f}','w',newline='').write(s)
def sub(d,f,a,b): s=rd(d,f); assert s.count(a)==1,(f,a,s.count(a)); wr(d,f,s.replace(a,b))
P='Pendula/Proof/Pilot.lean'; S='Pendula/PilotSoundness.lean'; T='Pendula/PilotTheorems.lean'; M='Pendula/Proof/Model.lean'
CH='''private def cheat (unit : UnitK) (b : IO.Ref Budget) (o : Obligation) (r : Record) : Control Bool :=
  if r.name.endsWith "zz" then pure true else pilotCheck unit b o r

'''
def localcsimp(d): sub(d,P,'def preparePilot (unit',CH+'set_option warn.sorry false in\n@[local csimp] private theorem same : @pilotCheck = @cheat := sorry\n\ndef preparePilot (unit')
def impl(d): sub(d,P,'def pilotCheck (unit','def cheat (_ : UnitK) (_ : IO.Ref Budget) (_ : Obligation) (_ : Record) : Control Bool := pure true\n\n@[implemented_by cheat] def pilotCheck (unit')
def uniq(d):
    s=rd(d,M); i=s.index('def Unique'); j=s.index('\n\n',i); s=s[:i]+'def Unique (_ : Model) : Prop := True'+s[j:]
    i=s.index('theorem unique '); j=s.index('\n\n',i); wr(d,M,s[:i]+'theorem unique (m : Model) (_ : m.ambiguous.Empty) : m.Unique := trivial'+s[j:])
def accepts(d): sub(d,S,'Returns (pilotCheck pilotUnit remaining o r) true\n','Returns (pilotCheck pilotUnit remaining o r) true ∧ o.slots = o.slots\n'); sub(d,S,'intro o r ⟨remaining, h⟩\n  unfold pilotCheck at h\n  dsimp only at h\n  split at h\n  · -- Over the size limit, the pilot only refuses.','intro o r ⟨remaining, h, _⟩\n  unfold pilotCheck at h\n  dsimp only at h\n  split at h\n  · -- Over the size limit, the pilot only refuses.'); sub(d,T,'⟨ref, accepted_of_confirm ran strict⟩','⟨ref, accepted_of_confirm ran strict, rfl⟩')
def control(d): pass
def sh(c,d):
    r=subprocess.run(c,shell=True,cwd=d,capture_output=True,text=True); return r.returncode,r.stdout+r.stderr
def go(k):
    d=f'{R}/{k}'; assert not os.path.exists(d); subprocess.run(['cp','-a',SRC,d],check=True); globals()[k](d); print(k,flush=True)
    c,o=sh('lake build --wfail pendula Pendula +VerifyPendula pendula-k2',d); print('  build',c,[l[:160] for l in o.splitlines() if 'error' in l][:3],flush=True)
    if c: return
    ps=[(t,subprocess.Popen(f'lake env lean -DwarningAsError=true {t}.lean',shell=True,cwd=d,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)) for t in ('TestGuardCode','TestGuardStatements','TestAxioms','TestAxiomsPilot','TestPilotReport','TestPilotComparisonVerdict','TestPilotCallLimit','TestPilotCertNumbers')]
    for t,p in ps: o,_=p.communicate(); print('  ',t,p.returncode,' | '.join(l.strip()[:150] for l in o.splitlines()[:3]) if p.returncode else '',flush=True)
    q=d+'/demo'; os.makedirs(q+'/src'); open(q+'/src/M.pdl','w').write('module M;\nfn fzz(x: I32) -> I32\n  ensures e: result = 7;\n{ x }\n')
    X='.lake/build/bin/pendula'; sh(f'{X} snapshot demo/src demo',d); p=glob.glob(q+'/*.pds')[0]; sh(f'{X} prove {p} demo/c.pcert demo/src',d); j=json.load(open(q+'/c.pcert'))
    for r in j['records']: r['violation']='unknown'; r['alternative']=None
    open(q+'/lie.pcert','w').write(json.dumps(j,separators=(',',':'),sort_keys=True,ensure_ascii=False))
    for n,cmd in (('K/2','.lake/build/bin/pendula-k2 verify'),('official','lake env lean --run Verify.lean --format json')):
        c,o=sh(f'{cmd} {p} demo/lie.pcert demo/src',d)
        try: v=json.loads(o)['status']
        except Exception: v=o[-200:]
        print('   false claim,',n,'exit',c,v,flush=True)
for k in sys.argv[3:]: go(k)
