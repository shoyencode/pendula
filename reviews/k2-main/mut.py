import subprocess
f='Pendula/Proof/Certificate.lean'; o=open(f,newline='').read()
E="!escaped && c == '\\\\'"; assert o.count(E)==1
for n,a,b in (('backslash always escapes the next one',E,"c == '\\\\'"),('bare e counts as exponent',"else if c.isDigit || (length > 0 && ['.', 'e'","else if c.isDigit || c == 'e' || (length > 0 && ['.', 'e'"),('bare e refused',"let exponent := length > 0 && (c == 'e'","let exponent := (c == 'e'"),('decimals not counted',"['.', 'e', 'E'","['e', 'E'"),('limit 40',"maxNumberLength : Nat := 20","maxNumberLength : Nat := 40")):
    assert o.count(a)==1,n; open(f,'w',newline='').write(o.replace(a,b))
    r=subprocess.run('lake build Pendula.Command && timeout 60 lake env lean --run TestCertificateNumbers.lean',shell=True,capture_output=True,text=True); print(n,'->','SURVIVES' if r.returncode==0 else 'caught',(r.stdout+r.stderr).strip().splitlines()[-1][-150:],flush=True)
open(f,'w',newline='').write(o)
