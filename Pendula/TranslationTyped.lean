import Pendula.Equality
import Pendula.TranslationDomain

/-!
What the reader guarantees about the types of a tree that it accepts (issue #170): the
induction on the program uses these facts, and nothing else of the reader.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "reader_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Reader (`Pendula.Proof.Reader ++ n.getId))

local elab "reader_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Reader (`Pendula.Proof.Reader ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

namespace Pendula.Proof

open Pendula.Front

/-- What a tree is read against. -/
structure Signature where
  program : Program -- the functions and constants declared before
  records : List RecordDecl
  tables : List TableDecl
  output : Ty
  calls : Bool -- not in a clause
  logic : Bool -- in a clause

/-- What the type of a node says of the types of its children, operation by operation. -/
def Shape (s : Signature) (locals : List (String × Ty)) (ty : Ty) (op : Op) (args : List K) :
    Prop :=
  match op, args with
  | .number n, [] => fitsI32 n = true ∧ ty = .i32
  | .boolean _, [] => ty = .bool
  | .ref x, [] => locals.lookup x = some ty ∨ (locals.lookup x = none ∧
      ∃ d, s.program.find? (·.name.text == x) = some d ∧ d.constant = true ∧ d.output = ty)
  | .call x, args => ∃ d, s.program.find? (·.name.text == x) = some d ∧ s.calls = true ∧
      d.constant = false ∧ d.output = ty ∧ args.map Tree.ty = d.params.map (·.2)
  | .record x labels, args => ∃ layout, ty = .record x layout ∧ labels.length = args.length ∧
      labels.length = layout.length ∧
      ∀ p ∈ labels.zip (args.map Tree.ty), layout.lookup p.1.text = some p.2
  | .field x, [a] => ∃ name layout, a.ty = .record name layout ∧ layout.lookup x = some ty
  | .tableEmpty x, [] => ∃ table ∈ s.tables, table.name.text = x ∧ ty = table.ty
  | .tableGet, [table, key] => ∃ name capacity payload record,
      table.ty = .table name capacity payload ∧ record ∈ s.records ∧ key.ty = .i32 ∧
        ty = .outcome record.ty ["Absent"]
  | .tableInsert, [table, key, quantity, holder] => (∃ name capacity payload,
      table.ty = .table name capacity payload) ∧ key.ty = .i32 ∧ quantity.ty = .i32 ∧
        holder.ty = .i32 ∧ ty = .outcome table.ty ["Doublon", "Pleine"]
  | .tableRemove, [table, key] => (∃ name capacity payload,
      table.ty = .table name capacity payload) ∧ key.ty = .i32 ∧
        ty = .outcome table.ty ["Absent"]
  | .binary symbol, [x, y] => x.ty = y.ty ∧
      ((symbol ∈ ["+", "-"] ∧ (x.ty = .i32 ∨ x.ty = .math) ∧ ty = x.ty) ∨
       (symbol ∈ ["<", ">", "<=", ">="] ∧ (x.ty = .i32 ∨ x.ty = .math) ∧ ty = .bool) ∨
       (symbol ∈ ["=", "!="] ∧ ty = .bool) ∨
       (symbol ∈ ["and", "or", "implies"] ∧ x.ty = .bool ∧ ty = .bool))
  | .negate, [x] => x.ty = .bool ∧ ty = .bool
  | .widen, [x] => x.ty = .i32 ∧ ty = .math
  | .branch, [guard, yes, no] => guard.ty = .bool ∧ yes.ty = ty ∧ no.ty = ty
  | .success, [x] => ∃ payload errors, ty = .outcome payload errors ∧ ty = s.output ∧
      x.ty = payload
  | .failure reason, [] => ∃ payload errors, ty = .outcome payload errors ∧ ty = s.output ∧
      reason ∈ errors
  | .bind _, [_, body] => body.ty = ty
  | .cases _ errors, subject :: ok :: branches => ∃ payload reasons,
      subject.ty = .outcome payload reasons ∧ branches.length = errors.length ∧
        errors.mergeSort = reasons.mergeSort ∧ ok.ty = ty ∧ ∀ b ∈ branches, b.ty = ty
  | _, _ => False

/-- The names that the child at `index` is read with. -/
def childLocals (locals : List (String × Ty)) (op : Op) (args : List K) (index : Nat) :
    List (String × Ty) :=
  match op, args.map Tree.ty, index with
  | .bind name, ty :: _, 1 => (name, ty) :: locals
  | .cases name _, .outcome ty _ :: _, 1 => (name, ty) :: locals
  | _, _, _ => locals

inductive Typed (s : Signature) : List (String × Ty) → K → Prop
  | node {locals : List (String × Ty)} {token : Token} {ty : Ty} {op : Op} {args : List K} :
      Shape s locals ty op args →
      (∀ p ∈ args.zipIdx, Typed s (childLocals locals op args p.2) p.1) →
      Typed s locals (.node token ty op args)

end Pendula.Proof
