import subprocess,json,os,itertools,shutil
T={k:f'/home/user/w/{k}/.lake/build/bin/pendula' for k in('k32','n32')}
ops=['=','!=','<','<=','>','>=','+','-','and','or','implies']
vals={'v':'Vec[I32]','n':'I32','b':'Bool','r':'R','w':'W'}
progs=[]
hdr='module V; record R { x: I32 } record W { v: Vec[I32] } '
hdr2='module V; record R { x: I32 } '
for h,vs in((hdr,'vnbrw'),(hdr2,'vnbr')):
  ps=', '.join(f'{x}: {vals[x]}' for x in vs)
  for o in ops:
    for a,b in itertools.product(vs,repeat=2):
      if h==hdr and 'w' not in(a,b):continue
      for ret,body in(('Bool',f'{a} {o} {b}'),('I32',f'if {a} {o} {b} then 1 else 0'),('I32',f'{a} {o} {b}')):
        progs.append(f'{h}fn f({ps}) -> {ret} {{ {body} }}')
  for f,ar in(('vec_length',1),('vec_get',2),('vec_push',2),('vec_set',3)):
    for k in range(0,5):
      for args in (itertools.product('vnb',repeat=k) if k<=3 else [('v','n','n','n')]):
        for ret in('I32','Vec[I32]'):
          if h==hdr2:progs.append(f'{h}fn f({ps}) -> {ret} {{ {f}[{", ".join(args)}] }}')
print(len(progs))
def run(k,*a):
  p=subprocess.run([T[k],*a,'--format','json','--lang','en'] if '--' not in a else [T[k],a[0],'--format','json','--lang','en',*a[1:]],capture_output=True,text=True,timeout=60)
  try:d=json.loads(p.stdout);return p.returncode,d.get('status'),[x['kind'] for x in d.get('diagnostics',[])],json.dumps(d.get('result'))[:80]
  except Exception:return p.returncode,'nojson',p.stdout[:80]+p.stderr[:80],None
from concurrent.futures import ThreadPoolExecutor
import collections
ch=collections.Counter();bad=[];acc=0
def one(i):
  os.makedirs(f'p{i}',exist_ok=True);f=f'p{i}/V.pdl';open(f,'w').write(progs[i]);return i,run('k32','compile',f),run('n32','compile',f)
with ThreadPoolExecutor(2) as ex:
  for i,o,n in ex.map(one,range(len(progs))):
    acc+=o[0]==0
    if o[:2]!=n[:2]:bad.append((progs[i],o,n))
    if o!=n:ch[(str(o[2]),str(n[2]))]+=1
print('accepted by old',acc,'exit or status differs',len(bad),bad[:5]);print('kind changes',dict(ch))
# run arguments
open('A.pdl','w').write('module V; fn f(v: Vec[I32], i: I32) -> I32 { vec_get[v, i] } fn g(n: I32) -> I32 { iterate[n, 0, i, s, s + i] } fn p(v: Vec[I32], x: I32) -> Vec[I32] { vec_push[v, x] }')
big='vec['+','.join(['1']*8193)+']';ok='vec['+','.join(['1']*8192)+']'
for a in(['V::f','vec[1,2]','1'],['V::f','vec[1,2]','2'],['V::f','vec[1,2]','-1'],['V::f','[1,2]','0'],['V::f','vec[1,','0'],['V::f','vec[]','0'],['V::f',big,'0'],['V::f',ok,'0'],['V::p',ok,'0'],['V::f','vec[3000000000]','0'],['V::f','vec[true]','0'],['V::f','vec[1,2]'],['V::f','','0'],['V::g','-1'],['V::g','5'],['V::g','100000000']):
  o,n=[run(k,'run',a[0],'A.pdl','--',*a[1:]) for k in T];print('SAME' if o[:2]==n[:2] and o[3]==n[3] else 'DIFF',[x[:14] for x in a],o,n)
for name,src in(('vec','module V; fn f(v: Vec[I32]) -> I32 { vec_length[v] }'),('it','module V; fn f() -> I32 { iterate[2, 0, i, s, s + i] }'),('okp','module V; fn f(a: I32) -> Bool ensures e: result = (a < 3); { a < 3 }'),('bad','module V; fn f(a: I32) -> Bool ensures e: result = (a < 4); { a < 3 }')):
  for k in T:
    d=f'pv-{name}-{k}';shutil.rmtree(d,ignore_errors=True);os.makedirs(d+'/s');os.makedirs(d+'/o');open(d+'/s/V.pdl','w').write(src)
    x=run(k,'snapshot',d+'/s',d+'/o');pds=[q for q in os.listdir(d+'/o')]
    p=f'{d}/o/{pds[0]}';r=run(k,'prove',p,d+'/c.pcert',d+'/s');print(name,k,r[:3],'cert',os.path.exists(d+'/c.pcert'),'diff',run(k,'diff',p,p)[:3], 'verify',run(k,'verify',p,d+'/c.pcert',d+'/s')[:3] if os.path.exists(d+'/c.pcert') else '-')
