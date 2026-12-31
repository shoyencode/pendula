# Runs every command of the official tool of one tree on one corpus; output is comparable byte for byte.
# usage: official.py TREE CORPUS OUT [verify-every-nth]
import subprocess,os,sys,shutil,re,random,json,hashlib
from concurrent.futures import ThreadPoolExecutor
T,C,OUT=sys.argv[1:4]; NV=int(sys.argv[4]) if len(sys.argv)>4 else 1
W='/tmp/official-work'; shutil.rmtree(W,ignore_errors=True); shutil.copytree(C,W)
X=T+'/.lake/build/bin/pendula'
def sh(*a):
    r=subprocess.run(a,capture_output=True,cwd=T,timeout=600)
    return f"$ {' '.join(a[1:] if a[0]==X else a)[:300]}\nexit {r.returncode}\n".encode()+r.stdout+b'\n--\n'+r.stderr+b'\n'
def verify(*a): return sh('lake','env','lean','--run','Verify.lean',*a)
def snap(src,d):
    os.makedirs(d,exist_ok=True); o=sh(X,'snapshot',src,d); p=sorted(x for x in os.listdir(d) if x.endswith('.pds'))
    return o,(d+'/'+p[0] if p else None)
def one(i,n):
    R=random.Random(n); d=f'{W}/{n}'; s=d+'/src'; fs=sorted(s+'/'+f for f in os.listdir(s)); out=[]
    out.append(sh(X,'compile',*fs))
    o,p=snap(s,d+'/snap'); out.append(o)
    if p:
        c=d+'/c.pcert'
        out.append(sh(X,'prove','--format','json','--verbose',p,c,s)); out.append(sh(X,'prove','--lang','en','--verbose',p,d+'/c2.pcert',s))
        if os.path.exists(c):
            g=open(c).read(); out.append(g.encode())
            if i%NV==0:
                out.append(verify('--format','json','--verbose',p,c,s)); 
                nums=list(re.finditer(r'\d+(?=[\],])',g))
                for k in range(2):
                    if nums:
                        m=R.choice(nums); t=g[:m.start()]+R.choice(['0','1','3','4294967295','4294967296'])+g[m.end():]
                    else: t=g.replace('unknown','closed',1)
                    if k==1:
                        t=g.replace('"unknown"','{"witness":{"values":[0,0,0]}}',1) if '"unknown"' in g else t+' '
                    f=f'{d}/x{k}.pcert'; open(f,'w').write(t); out.append(verify('--lang','en',p,f,s) if k else verify('--format','json','--verbose',p,f,s))
        for f in fs[:1]:
            t=open(f,encoding='utf8').read(); mod=re.search(r'module ([\w]+)',t); 
            for fn in re.findall(r'^fn (\w+)',t,re.M)[:3]:
                for a in ('1','-5 true','2147483647 2147483647','true 3','1 2 3','true true true','x'):
                    out.append(sh(X,'run','--format','json',f'{mod.group(1)}::{fn}',*fs,'--',*a.split()))
            # a changed program, for diff and mutations
            q=d+'/new'; shutil.copytree(s,q); g=q+'/'+os.path.basename(f)
            ops=[(' + ',' - '),('<=','<'),(' and ',' or '),('2147483647','2147483646'),('if true','if false'),(' = ',' != '),('(1','(2'),('>=','>')]
            R.shuffle(ops); u=t
            for a,b in ops:
                k=t.rfind(a)
                if k>0: u=t[:k]+b+t[k+len(a):]; break
            open(g,'w',encoding='utf8').write(u); o,p2=snap(q,d+'/snap2'); out.append(o)
            if p2: out.append(sh(X,'diff','--format','json','--verbose',p,p2)); out.append(sh(X,'diff','--lang','en',p2,p)); out.append(sh(X,'diff','--format','json',p,p))
            out.append(sh(X,'mutations','--format','json','--verbose',p,q)); out.append(sh(X,'mutations',p,s))
    r=b'\n'.join(out); open(f'{OUT}/{n}','wb').write(r); return r.count(b'\nexit ')+r.startswith(b'exit'),hash(0)
os.makedirs(OUT,exist_ok=True); ns=sorted(os.listdir(W))
with ThreadPoolExecutor(4) as e: rs=list(e.map(lambda a:one(*a),enumerate(ns)))
# errors of use, configuration and limits
d=W+'/'+[n for n in ns if n.startswith('ex-precise')][0]; p=d+'/snap/'+os.listdir(d+'/snap')[0]; c=d+'/c.pcert'; s=d+'/src'
g=open(c).read(); m=re.search(r'\[(\d+)',g); L=[]
for k,t in {'empty':'','bom':'\ufeff'+g,'dup':g.replace('{"format"','{"format":"x","format"',1),'extra':g.replace('{"format"','{"zz":1,"format"',1),'float':g.replace(m[0],m[0]+'.0',1),'exp':g.replace(m[0],'[1e100000',1),'neg':g.replace(m[0],'[-1',1),'long':g.replace(m[0],'['+'9'*400000,1),'over':g+' '*1100000,'deep':'['*100000}.items():
    open(f'{d}/{k}.pcert','w').write(t); L.append(verify('--format','json','--verbose',p,f'{d}/{k}.pcert',s))
L+=[verify(),verify('x'),verify('--format','json'),verify('--lang','en','--verbose',p,d+'/none',s),verify(p,c,T+'/examples'),verify('--bad'),sh(X),sh(X,'nope'),sh(X,'diff',p),sh(X,'prove',p),sh(X,'--help'),sh(X,'verify',p,c,s),sh(X,'mutations','--format','json',p,'/nope')]
many=lambda k:'module M;\n'+''.join(f'fn f{i}(a: I32, b: I32) -> I32\n  ensures e: result = (if a >= b then a else b);\n{{ if a >= b then a else b }}\n' for i in range(k))
deep='module M;\nfn f('+', '.join(f'x{i}: Bool' for i in range(14))+') -> Bool\n  ensures e: result = x0;\n{ '+' = '.join(['(if x%d then x%d else x%d)'%(i,(i+1)%14,(i+2)%14) for i in range(14)][:2])+' and '+' and '.join('(if x%d then x%d else x%d)'%(i,(i+1)%14,(i+2)%14) for i in range(2,14))+' }\n'
for n,t in (('many300',many(300)),('deep',deep),('vec','module M;\nfn f(x: I32) -> I32\n{ vec_get[vec[x], 0] }\n'),('iter','module M;\nfn f(x: I32) -> I32\n{ iterate[3, x, i, s, s] }\n'),('ids','module M;\nrecord Vec { a: I32 }\nfn vec(iterate: I32) -> I32\n  ensures e: result = iterate;\n{ iterate }\nfn vec_get(x: I32) -> I32\n  ensures e: result = x;\n{ vec(x) }\nfn g(v: Vec) -> I32\n  ensures e: result = v.a;\n{ v.a }\n'),('rec','module M;\nfn f(x: I32) -> I32\n{ f(x) }\n')):
    q=f'{W}/z{n}'; os.makedirs(q+'/src'); open(q+'/src/M.pdl','w').write(t); L.append(sh(X,'compile','--format','json',q+'/src/M.pdl')); o,p=snap(q+'/src',q+'/snap'); L.append(o)
    if p: L+=[sh(X,'prove','--format','json','--verbose',p,q+'/c.pcert',q+'/src'),verify('--format','json','--verbose',p,q+'/c.pcert',q+'/src')]
open(OUT+'/zz-errors','wb').write(b'\n'.join(L)); print('commands',sum(r[0] for r in rs)+len(L))
