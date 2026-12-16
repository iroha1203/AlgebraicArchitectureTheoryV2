import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeSquare

/-! # Assembling the polynomial primitives of Setting 10.1

## Implementation notes

The declaration and coefficient presentations use the same bundles and output
sorts. Their input coproducts index occurrences in different signatures, so
we precompose each bounded map with the inverse positional isomorphism.
Choosing frames would introduce additional data into this comparison.
The primitive theory has an empty equation family. Supported Laws are tested
separately on the resulting models.
-/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl
open SheafBridge (includeSort inclusion)

universe u
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {r : P.signature.SortType → ℕ} {b : SheafPolynomialDegreeBounds P.signature}
  (A : LocalData r b S U)

/-- The carrier of each retained sort in the coefficient presentation of Setting 10.1. -/
abbrev carriers (s : SortName U) : S.Modules := (A.carrier s.val s.property).obj

/-- Reindex a total operation for `realize`, keeping its declared degree bound. -/
def writeTotal (f : Total U) :
    Bounded (polynomialInputModule (carriers A) ((signature U).totalArity f).inputs)
      (carriers A ((signature U).totalArity f).output) (b.total f.val) :=
  readValue (atInputs (includeSort (inside f.property)) (carriers A)
    (congrArg Arity.inputs ((inclusion (inside f.property)).totalArity
      ⟨f.val, SheafBridge.retained _⟩))).symm
    (inputs_finiteLocallyFree _ (slots A.carrier))
    (inputs_finiteLocallyFree _ (slots (cut (inside f.property) A.carrier)))
    (slots A.carrier ((signature U).totalArity f).output).property
    (A.value (.total f.val) f.property)

/-- Reindex a quantity for `realize`, including the empty input profile. -/
def writeQuantity (q : Quantity U) :
    Bounded (polynomialInputModule (carriers A) ((signature U).quantityArity q).inputs)
      (carriers A ((signature U).quantityArity q).output) (b.quantity q.val) :=
  readValue (atInputs (includeSort (inside q.property)) (carriers A)
    (congrArg Arity.inputs ((inclusion (inside q.property)).quantityArity
      ⟨q.val, SheafBridge.retained _⟩))).symm
    (inputs_finiteLocallyFree _ (slots A.carrier))
    (inputs_finiteLocallyFree _ (slots (cut (inside q.property) A.carrier)))
    (slots A.carrier ((signature U).quantityArity q).output).property
    (A.value (.quantity q.val) q.property)

/-- Assemble the primitive model of Setting 10.1 with the ranks supplied by the sort fields. -/
def realize : Whole r b S U where
  str := {
    carrier := carriers A
    total := fun f => (writeTotal A f).val
    quantity := fun q => (writeQuantity A q).val }
  carrierRank s := RankValue.down (A.value (.sort s.val) s.property)
  bounded := ⟨fun f => (writeTotal A f).property, fun q => (writeQuantity A q).property⟩
  holds _ _ i := PEmpty.elim i

/-- Reading a total operation from `realize` recovers its bounded map on the declaring scope. -/
theorem decompose_realize_total (f : Total U) :
    (decompose (realize A)).value (.total f.val) f.property = A.value (.total f.val) f.property :=
  readValue_twice (totalIso (realize A) f)
    (inputs_finiteLocallyFree _ (slots (cut (inside f.property) A.carrier)))
    (inputs_finiteLocallyFree _ (slots A.carrier))
    (slots A.carrier ((signature U).totalArity f).output).property
    (A.value (.total f.val) f.property)

/-- Reading a quantity from `realize` recovers its bounded map on the declaring scope. -/
theorem decompose_realize_quantity (q : Quantity U) :
    (decompose (realize A)).value (.quantity q.val) q.property =
      A.value (.quantity q.val) q.property :=
  readValue_twice (quantityIso (realize A) q)
    (inputs_finiteLocallyFree _ (slots (cut (inside q.property) A.carrier)))
    (inputs_finiteLocallyFree _ (slots A.carrier))
    (slots A.carrier ((signature U).quantityArity q).output).property
    (A.value (.quantity q.val) q.property)

/-- The object comparison of Theorem 10.3 recovers every polynomial declaration
with its prescribed rank and degree bound. -/
theorem decompose_realize : decompose (realize A) = A := by
  have hv : (decompose (realize A)).value = A.value := by
    funext d h
    cases d with
    | sort _ => rfl
    | total f => exact decompose_realize_total A ⟨f, h⟩
    | quantity q => exact decompose_realize_quantity A ⟨q, h⟩
    | relation v => exact False.elim (IsEmpty.false v)
    | partialOp v => exact False.elim (IsEmpty.false v)
    | law _ => exact PUnit.ext _ _
  exact congrArg (fun v => (⟨A.carrier, v⟩ : LocalData r b S U)) hv

end SHIGURE.PolyBridge
