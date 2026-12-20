import Formal.SHIGURE.Part1.Laws
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.DeriveFintype

/-! # The primitive operations of the selected-bit problem

## Implementation notes

Proposition 21.16 uses the sorted Chapter 1 language, with three sorts
and finitely many unary total symbols. The indices written as one
through `m` are represented by `Fin m`. Only the selector and the bit
lookup vary with the input. The named constants and the zero bit are
maps out of the singleton sort, as in the original presentation.
-/

namespace SHIGURE.Query.Selected

/-- The field with two elements in Proposition 21.16. -/
abbrev Bit := ZMod 2

/-- Proposition 21.16. An arbitrary index and arbitrary bit table. -/
abbrev Input (m : ℕ) := Fin m × (Fin m → Bit)

/-- The three sorts of the primitive presentation. -/
inductive SortName where
  /-- The singleton from which the constants and selector are evaluated. -/
  | point
  /-- The set of named positions. -/
  | index
  /-- The field of bits. -/
  | bit
  deriving DecidableEq, Fintype

/-- Proposition 21.16. The complete finite list of primitive symbols. -/
inductive Symbol (m : ℕ) where
  /-- The variable selector from the singleton. -/
  | sigma
  /-- The variable lookup of a named bit. -/
  | beta
  /-- The fixed name of a given index. -/
  | name (i : Fin m)
  /-- The constant zero bit. -/
  | zero
  deriving DecidableEq, Fintype

/-- Proposition 21.16. The sorted unary signature of the selection law. -/
def signature (m : ℕ) : Signature.{0} where
  SortType := SortName
  Total := Symbol m
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity
    | .sigma => ⟨[.point], .index⟩
    | .beta => ⟨[.index], .bit⟩
    | .name _ => ⟨[.point], .index⟩
    | .zero => ⟨[.point], .bit⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- The total evaluator of Chapter 1 applies to every term in this signature. -/
instance noPartial (m : ℕ) : IsEmpty (signature m).Partial :=
  ⟨fun p => nomatch p⟩

variable {m : ℕ}

/-- Proposition 21.16. The two variable operations realize every possible
input. Conversely each pair of operations determines a unique input. -/
def operations (m : ℕ) : Input m ≃ (Unit → Fin m) × (Fin m → Bit) where
  toFun x := (fun _ => x.1, x.2)
  invFun p := (p.1 (), p.2)
  left_inv _ := rfl
  right_inv p := Prod.ext (funext fun a => by cases a; rfl) rfl

/-- Proposition 21.16. Interpret the symbols on a particular unknown input. -/
def realize (x : Input m) : Structure (signature m) where
  carrier
    | .point => Unit
    | .index => Fin m
    | .bit => Bit
  total
    | .sigma => fun u => (operations m x).1 (u .here)
    | .beta => fun i => (operations m x).2 (i .here)
    | .name i => fun _ => i
    | .zero => fun _ => (0 : Bit)
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity q := nomatch q

/-- The actual evaluation of the symbol σ on the unique point. -/
def selector (x : Input m) : Fin m :=
  (realize x).total (Symbol.sigma (m := m)) (Assignment.cons () Assignment.empty)

/-- The actual evaluation of the index constant indexed by `i`. -/
def named (x : Input m) (i : Fin m) : Fin m :=
  (realize x).total (Symbol.name i) (Assignment.cons () Assignment.empty)

/-- The actual evaluation of the symbol β on a given index. -/
def lookup (x : Input m) (i : Fin m) : Bit :=
  (realize x).total (Symbol.beta (m := m)) (Assignment.cons i Assignment.empty)

/-- The selected index and all primitive bit queries reproduce the
entire unconditioned input, regardless of whether its law holds. -/
theorem realize_input (x : Input m) :
    (selector x, fun i => lookup x (named x i)) = x := rfl

/-- Proposition 21.16. There is no hidden relation between selector
and data before imposing the law. -/
theorem realizes_all (m : ℕ) :
    Function.Surjective (fun x : Input m => (selector x, fun i => lookup x (named x i))) :=
  fun x => ⟨x, realize_input x⟩

end SHIGURE.Query.Selected
