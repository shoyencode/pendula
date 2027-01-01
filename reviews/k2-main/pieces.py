import subprocess,re
g=lambda *a:subprocess.run(['git',*a],capture_output=True,text=True,check=True).stdout
old="0484400 21398be 757d907 5bd388e 02ed2f7 08570c6 f564f3f bb623bf f33edbc c981dea 7dc77ba b888558 2743076 e2e959e a74b3e1 ade5645 3d762c7 26daa42 dfa1e26 6eb311f ddf7c50 76a96bd f244747 d139924 0075772 f57831b b4ef9bc 34513e5 038e4c1 7132f2f 7e48494 9d81b45".split()
new=['6b8463f','3e9e37a','bdc92c8']+[l for l in g('for-each-ref','--format=%(refname:short)','refs/remotes/origin/claude/k2-piece-*').split()]
ren=dict([('Blocs.pdl','Blocks.pdl'),('Colonnes.pdl','Columns.pdl'),('LemmesNoyau.lean','KernelLemmas.lean'),('Naturels.pdl','Naturals.pdl'),('Ponderation.pdl','Scaling.pdl'),('Somme.pdl','Sum.pdl'),('Temoin.pdl','Witness.pdl')])
def tree(c):return {l.split('\t')[1]:l.split()[2] for l in g('ls-tree','-r',c).splitlines()}
fo,fn=tree(old[-1]),tree(new[-1])
print(len(new))
prev=None
for i,(o,n) in enumerate(zip(old,new),1):
  A=tree(o);B=tree(n); r=lambda p:re.sub(r'[^/]+$',lambda m:ren.get(m[0],m[0]),p) if p.startswith('examples-noyau/') else p
  AA={r(p):h for p,h in A.items()}
  msg=[]
  if set(AA)!=set(B):msg.append(('onlyold',set(AA)-set(B),'onlynew',set(B)-set(AA)))
  # content: unchanged where final is unchanged; final where old was final
  odd=[p for p in B if p in AA and B[p]!=AA[p] and B[p]!=fn.get(p)]
  odd2=[p for p in B if p in AA and B[p]==AA[p] and fo.get(next((q for q in A if r(q)==p),p))!=fn.get(p)]
  if odd:msg.append(('changed-not-final',odd))
  if odd2:msg.append(('not-updated',odd2))
  if i>3 and g('rev-parse',n+'^').strip()!=g('rev-parse',new[i-2]).strip():msg.append('NOT STACKED')
  cs=g('show',n+':scripts/check.sh')
  miss=[t for t in re.findall(r'[\w/-]*Test\w+\.lean|[\w/-]+Lemmas\.lean',cs) if t not in B]
  if miss:msg.append(('missing',miss))
  print(i,msg or 'ok')
