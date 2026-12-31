import sys
for d in sys.argv[1:]:
    p=d+'/TestGuardCode.lean'; s=open(p,newline='').read(); crlf='\r\n' in s; s=s.replace('\r\n','\n')
    i=s.index('/-- Types with many constructors'); j=s.index('/-- A name part with a leading `_`')
    s=s[:i]+'''/-- Is `T.ctorIdx` the one that Lean writes for a type with many constructors? Through
`implemented_by`, it runs an `unsafe` function that reads the tag of the value in memory:
the number of its constructor. A pair written by hand can run anything. -/
private def leanIndex (env : Environment) (type : Name) : Bool := Id.run do
  let some (.inductInfo info) := env.find? type | return false
  let some (.defnInfo index) := env.find? (type.str "ctorIdx") | return false
  let some (.defnInfo code) := env.find? ((type.str "ctorIdx").str "_impl") | return false
  let value := info.numParams + 1 + info.numIndices
  let args := index.value.getLambdaBody.getAppArgs
  return info.numCtors > 1 && index.type == code.type &&
    code.value.getLambdaBody matches .app (.app (.const ``getObjTagNat _) _) (.bvar 0) &&
    code.value.getNumHeadLambdas == value && index.value.getNumHeadLambdas == value &&
    index.value.getLambdaBody.isAppOf (type.str "casesOn") &&
    args.size == value + 1 + info.numCtors && args[value]? == some (.bvar 0) &&
    (List.range info.numCtors).all fun i =>
      args[value + 1 + i]?.any (·.getLambdaBody == .lit (.natVal i))

'''+s[j:]
    def r(a,b,n=1):
        nonlocal_s=globals(); assert s.count(a)==n,(a,s.count(a)); return s.replace(a,b)
    s=r('private def refusal (name : Name)','private def refusal (env : Environment) (name : Name)')
    s=r('if indexedType type then none else some "is unsafe"','if leanIndex env type then none else some "is unsafe"')
    s=r('indexedType name.getPrefix','leanIndex env name.getPrefix')
    s=r('refusal name info then','refusal env name info then')
    assert 'indexedType' not in s
    open(p,'w',newline='').write(s.replace('\n','\r\n') if crlf else s)
    p=d+'/TestGuardPrivate.lean'; s=open(p,newline='').read(); crlf='\r\n' in s; s=s.replace('\r\n','\n')
    s=r('  refused "unsafe equation in Verify.lean"','''  refused "constructor index replaced" "implemented_by Pendula.U.ctorIdx" "
set_option genCtorIdx false in
inductive Pendula.U where
  | a | b
unsafe def Pendula.U.ctorIdx._impl (_ : Nat) : Bool := true
@[implemented_by Pendula.U.ctorIdx._impl] def Pendula.U.ctorIdx (_ : Nat) : Bool := false
"
  refused "unsafe equation in Verify.lean"''')
    open(p,'w',newline='').write(s.replace('\n','\r\n') if crlf else s)
