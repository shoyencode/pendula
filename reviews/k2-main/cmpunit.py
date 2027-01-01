import re,json,collections
M=json.load(open('/tmp/map.json'))
a=open('/tmp/unit-k32.txt').read();b=open('/tmp/unit-n32.txt').read()
pos=re.compile(r'(Token\.mk "[^"]*") (.*?) ("(?:[^"\\]|\\.)*")')
s=lambda t:pos.sub(r'\1 P \3',t)
a=re.sub(r'"(?:[^"\\]|\\.)*"',lambda q:re.sub(r"[^\W\d][\w']*",lambda x:M.get(x[0],x[0]),q[0]),a)
a,b=s(a),s(b); print('tokens',len(pos.findall(open('/tmp/unit-k32.txt').read())),len(pos.findall(open('/tmp/unit-n32.txt').read())),'equal in order',a==b)
D='(Pendula.Front.Decl.mk Pendula.Front.Ty '
A,B=a.split(D),b.split(D); print(len(A),len(B))
nm=lambda x:re.search(r' P "([^"]*)"',x)[1]
# strip trailing list glue
st=lambda x:re.sub(r'\(List\.cons\.\{0\} \(Pendula\.Front\.Decl Pendula\.Front\.Ty\) $','',x).strip()
if a!=b:
  da={nm(x):st(x) for x in A[1:]};db={nm(x):st(x) for x in B[1:]}
  print('same names',set(da)==set(db),len(da)); bad=[k for k in da if da[k]!=db.get(k)]; print('bodies differ',bad)
  print('order differs at', [(nm(x),nm(y)) for x,y in zip(A[1:],B[1:]) if nm(x)!=nm(y)][:6])
  for k in bad[:3]:
    x,y=da[k],db[k]; i=next((i for i,(p,q) in enumerate(zip(x,y)) if p!=q),min(len(x),len(y)));print(k,len(x),len(y),x[max(0,i-150):i+150],'\n ----',y[max(0,i-150):i+150])
