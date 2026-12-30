import Pendula.PilotCommand

/-!
K/2's command refuses a certificate that holds a very long number before parsing
it: with 900,000 digits, parsing alone takes minutes.
-/

open Pendula.PilotCommand

private def expect (text : String) (long : Bool) : IO Unit :=
  unless longNumber text == long do
    throw <| IO.userError s!"CERT_NUMBER {text.take 80}: expected {long}"

#eval do
  -- The largest numbers that a certificate can use have 10 digits.
  expect "{\"witness\":{\"values\":[4294967295,0,256]}}" false
  expect s!"[{String.ofList (List.replicate 20 '9')}]" false
  expect s!"[{String.ofList (List.replicate 21 '9')}]" true
  expect s!"[-{String.ofList (List.replicate 21 '9')}]" true
  expect s!"[1.{String.ofList (List.replicate 30 '0')}]" true
  -- A hash, in a string, is not a number; an escaped quote does not end the string.
  expect s!"\{\"snapshot\":\"{String.ofList (List.replicate 64 '1')}\"}" false
  expect s!"\{\"name\":\"a\\\"{String.ofList (List.replicate 64 '1')}\"}" false
  expect s!"\{\"name\":\"a\\\\\",\"n\":{String.ofList (List.replicate 64 '1')}}" true
