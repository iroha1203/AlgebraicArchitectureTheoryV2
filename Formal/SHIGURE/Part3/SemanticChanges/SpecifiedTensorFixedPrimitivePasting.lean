import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveMixedPasting
import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCoefficientPasting
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorPrimitiveTransport

/-! # The specified-domain tensor coefficient comparisons at a single translation

## Implementation notes

A single translation in Theorem 7.6 need not extend to a chosen context
family. Use the global theory rows and the primitive evaluation over its
own quotient arrow, preserving both independent original models.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory.Specified

open CategoryTheory FixedPrimitiveChange

variable {k : Type u} [CommRing k] {P Q : Presentation k} (i : Interpretation P Q)
  {R S T : CommAlgCat.{u} k}

local notation "fam" => TheoryRows.assemble (tensorRows k) tensorUnitNatural tensorCompNatural

/-- Theorem 7.6. The family action uses precisely the coefficient
square of the chosen concrete interpretation. -/
theorem primitiveCoefficientAction_eq (b : R ⟶ S) :
    CoefficientTheoryFamily.fixedChange (fam) i.arrow b =
      nativeTransport (coefficientChange P b) (coefficientChange Q b)
        (eqToIso (coefficient_square i b)) := by
  unfold CoefficientTheoryFamily.fixedChange
  rw [(tensorRows k).readInterchange tensorUnitNatural tensorCompNatural b i.arrow]
  rfl

/-- Theorem 7.6. Apply the actual scalar unit on both endpoint models,
and reflect it through the primitive linear maps. -/
def primitiveCoefficientUnit (R : CommAlgCat.{u} k) :=
  CoefficientTheoryFamily.fixedPresentationUnit (fam) i.arrow
    (fun A : CommAlgCat.{u} k => primitiveComparisonEquivalence (R := A) i) R

/-- Theorem 7.6. The scalar tower at this translation lifts to all
changes preserving the full submodules and their comparison squares. -/
def primitiveCoefficientComposition (b : R ⟶ S) (c : S ⟶ T) :=
  CoefficientTheoryFamily.fixedPresentationComposition (fam) i.arrow
    (fun A : CommAlgCat.{u} k => primitiveComparisonEquivalence (R := A) i) b c

variable {U V : Context P} {X Y : Context Q}
  (a : U ≤ V) (b : X ≤ Y) (small : Supported i U X) (large : Supported i V Y)

/-- Theorem 7.6. The actual single-translation restriction and coefficient
change commute on the primitive groupoids, independently at both ends. -/
def primitiveCoefficientContext (f : R ⟶ S) :=
  presentMixed
    (primitiveComparisonEquivalence (R := R) (restrictRepresentative i V Y large))
    (primitiveComparisonEquivalence (R := R) (restrictRepresentative i U X small))
    (primitiveComparisonEquivalence (R := S) (restrictRepresentative i V Y large))
    (primitiveComparisonEquivalence (R := S) (restrictRepresentative i U X small))
    (nativeTransportMixedOfEq
      (primitiveContextSquare i a b small large R)
      (coefficient_square (restrictRepresentative i U X small) f)
      (coefficient_square (restrictRepresentative i V Y large) f)
      (primitiveContextSquare i a b small large S)
      (coefficient_square (Context.between a) f)
      (coefficient_square (Context.between b) f))

end SHIGURE.SemanticChanges.TensorTheory.Specified
