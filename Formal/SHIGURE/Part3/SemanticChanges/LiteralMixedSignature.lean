import Formal.SHIGURE.Part3.SemanticChanges.SharedPrimitiveNames
import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheories

/-! # The actual mixed signature with a single closed fixed vocabulary

Construction 7.5 shares all five fixed name families once. Every nonfixed
source sort receives one additional total map symbol to its quotient-theory
image on the target side. The fixed-theory arrow need not have a literal
name-only interpretation representative.

## Implementation notes

The primitive families use the explicit fixed/source-only/target-only sum.
Arity construction on the fixed summand uses the complete original fixed
arity, including its result sort. Additional map arities use the quotient's
sort map directly, avoiding a choice of a raw interpretation at this layer.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory SharedPrimitiveNames

variable {K : Signature.{u}}

/-- Reindex every input position and the result sort of an original arity. -/
def mapArity {A B : Type u} (f : A → B) (a : Arity A) : Arity B :=
  ⟨a.inputs.map f, f a.output⟩

/-- One fixed sort family and the two independent nonfixed sort families. -/
abbrev SortName (P Q : ClosedFixedTheory K) := Shared P.names.val.onSort Q.names.val.onSort

/-- Original source sorts enter their shared or source-only literal summand. -/
def leftSort (P Q : ClosedFixedTheory K) : P.theory.signature.SortType → SortName P Q :=
  left P.names.val.onSort Q.names.val.onSort

/-- Original target sorts independently enter the shared or target-only summand. -/
def rightSort (P Q : ClosedFixedTheory K) : Q.theory.signature.SortType → SortName P Q :=
  right P.names.val.onSort Q.names.val.onSort

/-- The original fixed sort has exactly one literal copy. -/
def sharedSort (P Q : ClosedFixedTheory K) : K.SortType → SortName P Q := Sum.inl

/-- Only source sorts outside the entire fixed sort image receive map symbols. -/
abbrev VariableSort (P : ClosedFixedTheory K) := Nonfixed P.names.val.onSort

/-- The fixed and the two independent original total-symbol families. -/
abbrev OriginalTotal (P Q : ClosedFixedTheory K) := Shared P.names.val.onTotal Q.names.val.onTotal

/-- The fixed and the two independent relation-symbol families. -/
abbrev Relation (P Q : ClosedFixedTheory K) := Shared P.names.val.onRel Q.names.val.onRel

/-- The fixed and the two independent partial-symbol families. -/
abbrev Partial (P Q : ClosedFixedTheory K) := Shared P.names.val.onPartial Q.names.val.onPartial

/-- The fixed and the two independent original quantity-symbol families. -/
abbrev Quantity (P Q : ClosedFixedTheory K) := Shared P.names.val.onQuantity Q.names.val.onQuantity

/-- The original total arities retain all fixed and endpoint input/result sorts. -/
def originalTotalArity (P Q : ClosedFixedTheory K) : OriginalTotal P Q → Arity (SortName P Q)
  | .inl k => mapArity (sharedSort P Q) (K.totalArity k)
  | .inr (.inl b) => mapArity (leftSort P Q) (P.theory.signature.totalArity b.val)
  | .inr (.inr c) => mapArity (rightSort P Q) (Q.theory.signature.totalArity c.val)

/-- Relation contexts retain each original input position. -/
def relationInputs (P Q : ClosedFixedTheory K) : Relation P Q → List (SortName P Q)
  | .inl k => (K.relInputs k).map (sharedSort P Q)
  | .inr (.inl b) => (P.theory.signature.relInputs b.val).map (leftSort P Q)
  | .inr (.inr c) => (Q.theory.signature.relInputs c.val).map (rightSort P Q)

/-- The partial arities retain both original input and result sorts. -/
def partialArity (P Q : ClosedFixedTheory K) : Partial P Q → Arity (SortName P Q)
  | .inl k => mapArity (sharedSort P Q) (K.partialArity k)
  | .inr (.inl b) => mapArity (leftSort P Q) (P.theory.signature.partialArity b.val)
  | .inr (.inr c) => mapArity (rightSort P Q) (Q.theory.signature.partialArity c.val)

/-- The quantity arities also retain every original input and result sort. -/
def quantityArity (P Q : ClosedFixedTheory K) : Quantity P Q → Arity (SortName P Q)
  | .inl k => mapArity (sharedSort P Q) (K.quantityArity k)
  | .inr (.inl b) => mapArity (leftSort P Q) (P.theory.signature.quantityArity b.val)
  | .inr (.inr c) => mapArity (rightSort P Q) (Q.theory.signature.quantityArity c.val)

/-- Construction 7.5's actual signature, with one shared fixed copy and only
the source-variable total map symbols added to the original total family. -/
def signature (P Q : ClosedFixedTheory K) (f : P ⟶ Q) : Signature.{u} where
  SortType := SortName P Q
  Total := OriginalTotal P Q ⊕ VariableSort P
  Rel := Relation P Q
  Partial := Partial P Q
  Quantity := Quantity P Q
  totalArity
    | .inl n => originalTotalArity P Q n
    | .inr s => ⟨[leftSort P Q s.val],
        rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s.val)⟩
  relInputs := relationInputs P Q
  partialArity := partialArity P Q
  quantityArity := quantityArity P Q

/-- The source insertion of an original total operation never selects an added map symbol. -/
def leftTotal (P Q : ClosedFixedTheory K) : P.theory.signature.Total → OriginalTotal P Q ⊕ VariableSort P :=
  Sum.inl ∘ left P.names.val.onTotal Q.names.val.onTotal

/-- The target insertion independently retains its original total operation. -/
def rightTotal (P Q : ClosedFixedTheory K) : Q.theory.signature.Total → OriginalTotal P Q ⊕ VariableSort P :=
  Sum.inl ∘ right P.names.val.onTotal Q.names.val.onTotal

/-- The actual additional map symbol has its original source and translated target arity. -/
theorem map_symbol_arity (P Q : ClosedFixedTheory K) (f : P ⟶ Q) (s : VariableSort P) :
    (signature P Q f).totalArity (.inr s) =
      ⟨[leftSort P Q s.val],
        rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s.val)⟩ := rfl

end SHIGURE.SemanticChanges.LiteralMixed
