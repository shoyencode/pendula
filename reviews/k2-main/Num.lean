import Pendula.Proof.Certificate
open Pendula.Proof
/- What `longNumber` lets through must be cheap; what it refuses must never be a canonical certificate. -/
def timed (label : String) (t : String) : IO Unit := do
  let s ← IO.monoMsNow
  let r := match Certificate.decode t with | .ok _ => "accepted" | .error e => (e.take 40).toString
  IO.println s!"{label}: {r} ({t.utf8ByteSize} bytes) {(← IO.monoMsNow) - s} ms"
def rep (n : Nat) (s : String) := String.join (List.replicate n s)
def cert (vals : String) := "{\"format\":\"" ++ formatVersion ++ "\",\"records\":[{\"alternative\":null,\"ambiguous\":\"unknown\",\"domain\":{\"witness\":{\"values\":[" ++ vals ++ "]}},\"name\":\"f\",\"undefinedPost\":\"unknown\",\"violation\":\"unknown\"}],\"snapshot\":\"\",\"subject\":\"\"}"
def main : IO Unit := do
  timed "plain" (cert "1,2")
  timed "45,000 numbers of 20 digits" (cert (",".intercalate (List.replicate 45000 (rep 20 "9"))))
  timed "45,000 x 0.000000000000000001" (cert (",".intercalate (List.replicate 45000 "0.000000000000000001")))
  timed "one exponent after a space" (cert "1 e100000")
  timed "exponent, no digits before" (cert "e100000")
  timed "-1e100000" (cert "-1e100000")
  timed "1.0e100000" (cert "1.0e100000")
  timed "unicode digits" (cert ("1" ++ rep 100000 "\u0661"))
  timed "after escaped quote" ("{\"a\\\"\":1e100000}")
  timed "after unicode escape" ("{\"a\\u0022\":1e100000}")
  timed "after double backslash" ("{\"a\\\\\":1e100000}")
  timed "broken string then number" ("\"\n\" 1e100000")
  timed "1 MiB of [" (rep 1000000 "[")
  timed "string with escapes 1 MiB" ("{\"a\":\"" ++ rep 170000 "\\u0041" ++ "\"}")
  timed "true/false/null next to numbers" "[true,false,null,1,true]"
