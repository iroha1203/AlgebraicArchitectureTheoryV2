import Formal.SHIGURE.Part4.DoubleDescent.SumObservationData
import Formal.SHIGURE.Part1.Reading

/-! # The named observation of Example 10.9 as a native quantity

## Implementation notes

Keep the three declarations distinct even when their carriers coincide.
The arity of the quantity records both input positions. Its interpretation
is addition on the chosen group, so that translation of states can be
tested by composition with the actual Chapter 2 observation.
-/

namespace SHIGURE.SumObservation
universe u

/-- The two state variables and the observation target in Example 10.9. -/
inductive Name : Type u
  /-- The first state variable. -/
  | x
  /-- The second state variable. -/
  | y
  /-- The observed value. -/
  | t

/-- One named quantity with both inputs and the observation target. -/
def signature : Signature.{u} where
  SortType := Name
  Total := PEmpty
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PUnit
  totalArity f := nomatch f
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity _ := ⟨[.x,.y],.t⟩

/-- No extra Law is needed to name the observation. -/
def presentation : PrimitivePresentation.{u} where
  signature := signature
  laws := ⟨PEmpty, (fun i => nomatch i), fun i => nomatch i⟩
  derived i := nomatch i

variable (A : Type u) [AddGroup A]

/-- The native structure for the observation of the two state variables. -/
def state : Structure signature.{u} where
  carrier _ := A
  total f := nomatch f
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity _ e := e.head + e.tail.head

/-- Read the specified binary symbol itself. -/
def joint : StateObservation (state A) := .ofTotalSymbol (.quantity PUnit.unit)

/-- The first variable in the observation product. -/
def first : (joint A).product.Index := ⟨Name.x, .here⟩

/-- The second variable in the observation product. -/
def second : (joint A).product.Index := ⟨Name.y, .there .here⟩

variable {A}

/-- Represent a state by its two typed positions. -/
def pair (p : A × A) : (joint A).product.Values (state A).carrier :=
  ObservationProduct.ofAssignment (Γ := [Name.x,Name.y]) (X := (state A).carrier)
    (.cons p.1 (.cons p.2 .empty))

/-- Evaluation of the quantity is precisely the observation in Example 10.9. -/
theorem read_pair (p : A × A) : (joint A).read (pair p) = observe p := rfl

end SHIGURE.SumObservation
