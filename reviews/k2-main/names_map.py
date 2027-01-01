import subprocess,re,difflib,collections,sys
O='9d81b45';N='origin/claude/k2-piece-32-faster-check'
g=lambda *a:subprocess.run(['git',*a],capture_output=True,text=True,check=True).stdout
pairs=[(f,f) for f in g('diff','--name-only','--diff-filter=M','--no-renames',O,N).split()]
pairs+=[('examples-noyau/%s'%a,'examples-noyau/%s'%b) for a,b in [('Blocs.pdl','Blocks.pdl'),('Colonnes.pdl','Columns.pdl'),('LemmesNoyau.lean','KernelLemmas.lean'),('Naturels.pdl','Naturals.pdl'),('Ponderation.pdl','Scaling.pdl'),('Somme.pdl','Sum.pdl'),('Temoin.pdl','Witness.pdl')]]
tok=lambda s:re.findall(r"[^\W\d][\w'!?]*|\s+|.",s.replace('\r',''),re.S)
m=collections.defaultdict(collections.Counter);res=[]
for a,b in pairs:
  A=[t for t in tok(g('show',f'{O}:{a}')) if not t.isspace()];B=[t for t in tok(g('show',f'{N}:{b}')) if not t.isspace()]
  for op,i,j,k,l in difflib.SequenceMatcher(None,A,B,autojunk=False).get_opcodes():
    if op=='equal':continue
    if j-i==l-k and all(re.match(r'[^\W\d]',x) or x==y for x,y in zip(A[i:j],B[k:l])):
      for x,y in zip(A[i:j],B[k:l]):
        if x!=y:m[x][y]+=1
    else:res.append((a,' '.join(A[max(0,i-3):j+2])[:150],' '.join(B[max(0,k-3):l+2])[:150]))
for x in sorted(m):print(x,dict(m[x]))
rev=collections.defaultdict(set)
for x in m:
  for y in m[x]:rev[y].add(x)
print('NOT INJECTIVE',{y:v for y,v in rev.items() if len(v)>1})
print('OTHER');[print(r) for r in res if not r[0] in('Pendula/CommandCore.lean','Pendula/Compiler.lean','Pendula/Diagnostics.lean','Pendula/Eval.lean','DIAGNOSTICS.md','LANGUAGE.md','TestDiagnostics.lean')]
M={x:list(m[x])[0] for x in m if len(m[x])==1}; print('ambiguous',[x for x in m if len(m[x])>1])
print('CAPTURE CANDIDATES')
for a,b in pairs:
  if a.endswith('.md') or a in('TestDiagnostics.lean',):continue
  A=set(tok(g('show',f'{O}:{a}')))
  c=[(x,y) for x,y in M.items() if x in A and y in A]
  if c:print(a,c)
import json;json.dump(M,open('/tmp/map.json','w'))
