import MiniRustSpec.Lang.Types

namespace MiniRust

open Specr
open Lean (Json ToJson FromJson toJson fromJson?)

/-- High-level mathematical values of MiniRust (`spec/lang/values.md`). -/
inductive Value (Prov : Type) where
  | Int : Int → Value Prov
  | Bool : Bool → Value Prov
  | Ptr : Pointer Prov → Value Prov
  | Tuple : List (Value Prov) → Value Prov
  | Variant (discriminant : Int) (data : Value Prov)
  | Union : List (List (AbstractByte Prov)) → Value Prov
  deriving Repr, FromJson, ToJson

mutual
  def Value.beq {Prov : Type} [BEq Prov] : Value Prov → Value Prov → _root_.Bool
    | .Int a, .Int b => a == b
    | .Bool a, .Bool b => a == b
    | .Ptr a, .Ptr b => a == b
    | .Tuple a, .Tuple b => Value.beqList a b
    | .Variant d1 v1, .Variant d2 v2 => d1 == d2 && Value.beq v1 v2
    | .Union a, .Union b => a == b
    | _, _ => false

  def Value.beqList {Prov : Type} [BEq Prov] : List (Value Prov) → List (Value Prov) → _root_.Bool
    | [], [] => true
    | x :: xs, y :: ys => Value.beq x y && Value.beqList xs ys
    | _, _ => false
end

instance {Prov : Type} [BEq Prov] : BEq (Value Prov) := ⟨Value.beq⟩

/-- Result of place evaluation: pointer together with static alignment flag. -/
structure Place (Prov : Type) where
  ptr : Pointer Prov
  aligned : Bool
  deriving Repr, BEq, Ord, FromJson, ToJson

def unitValue {Prov : Type} : Value Prov :=
  .Tuple []

end MiniRust
