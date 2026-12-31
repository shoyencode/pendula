import sys
def L(f):
    d={}
    for l in open(f):
        if l.startswith('AX'): continue
        k,n,t,v=l.rstrip('\n').split('\t'); d[n]=(k,t,v)
    return d
a,b=L(sys.argv[1]),L(sys.argv[2])
aux=lambda n:any(x in n for x in('match_','._','_proof','eq_','_sizeOf','.rec','casesOn','below','brecOn','noConf','_unary','_mutual','inj'))
g=[n for n in a if n not in b]; ch=[n for n in a if n in b and a[n]!=b[n]]
print('constants',len(a),len(b),'gone',len(g),[n for n in g if not aux(n)]); print('type changed',[n for n in ch if a[n][1]!=b[n][1] and not aux(n)]); print('kind changed',[(n,a[n][0],b[n][0]) for n in ch if a[n][0]!=b[n][0] and not aux(n)]); print('body changed',[n for n in ch if a[n][1]==b[n][1] and not aux(n)]); print('axioms',[n for n in b if b[n][0]=='axiom'])
