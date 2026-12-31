# order of the guard's steps: cheap refusals on the library, then leanchecker, then each entry file
import sys
for d in sys.argv[1:]:
    p=d+'/TestGuardCode.lean'; s=open(p,newline='').read(); crlf='\r\n' in s; s=s.replace('\r\n','\n')
    def r(a,b):
        global s; assert s.count(a)==1,a; s=s.replace(a,b)
    imp='    let env ← importModules (modules.map ({ module := · })) {} (loadExts := false)\n'
    rep='    replayAll path modules\n    for file in entryFiles do replayAll path #[file]\n'
    thr='    unless failures.isEmpty do throwError "Code guard:\\n{"\\n".intercalate failures.toList}"\n'
    r(imp,''); r(rep,''); a='    let mut failures : Array String := #[]\n    -- One entry'
    r(a,imp+'    let mut failures := codeFailures env ++ otherAxioms env\n'+thr.replace('    unless','    unless',1)+'    -- Before the entry files are loaded: both at once need more memory than the gate has.\n'+rep+'    -- One entry')
    open(p,'w',newline='').write(s.replace('\n','\r\n') if crlf else s)
