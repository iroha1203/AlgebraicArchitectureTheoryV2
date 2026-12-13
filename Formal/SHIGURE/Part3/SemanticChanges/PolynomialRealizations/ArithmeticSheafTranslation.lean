import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTranslation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheaf
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationPullback

/-! # Arithmetic Laws under interpretation of locally free models

## Implementation notes

The actual sheaf operations act on module points. The comparison with the
Part I pullback uses identity maps on these points, so the three arithmetic
operations agree directly without choosing frames or transporting along an
equality of dependent structures.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels

open AlgebraicGeometry CategoryTheory RealizationFamilies

variable {k : Type u} [CommRing k] {X Y : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (i : Interpretation S T) (A : LocallyFreePolynomialModels X T) (c : k →+* Γ(X, ⊤))
  {Δ : List S.signature.SortType} {s : S.signature.SortType}

/-- For Proposition 7.9(4), the interpreted total operations and quantities
on a test give a structure map fixing each input and output point. -/
private def evaluationComparison (g : Y ⟶ X) :
    StructureMap ((A.interpretationPullback i).str.toStructure Y g)
      (i.pullback.obj (A.toModel Y g)).obj where
  onSort _ := id
  total_comm f xs := A.interpretationStructure_total i Y g f xs
  quantity_comm q xs := A.interpretationStructure_quantity i Y g q xs
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- Proposition 7.9(4) on each test. Substitution preserves the value of
every Definition 6.1 term, with scalars acting through the given test map. -/
theorem arithmetic_interpretation (g : Y ⟶ X)
    (x : Assignment (fun t => ModulePoint (A.str.carrier (i.onSort t)) g) Δ)
    (p : PolynomialTerm k S.signature Δ s) :
    ((A.interpretationPullback i).str.arithmetic c g).value x p =
      (A.str.arithmetic c g).value (x.mapSorts i.onSort) (translateArithmetic i p) := by
  rw [value_translateArithmetic i (A.toModel Y g).property]
  exact CarrierArithmetic.value_map _ _ (evaluationComparison i A g)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) x p

/-- Proposition 7.9(4) for one Law on a test. The typed interpretation
retains all argument positions even when it identifies sorts. -/
theorem satisfies_interpretation_iff (g : Y ⟶ X) (L : PolynomialLaw k S.signature Δ s) :
    ((A.interpretationPullback i).str.arithmetic c g).Satisfies L ↔
      (A.str.arithmetic c g).Satisfies (translateArithmeticLaw i L) := by
  rw [satisfies_translateArithmeticLaw_iff i (A.toModel Y g).property]
  apply forall_congr'
  intro x
  rw [arithmetic_interpretation, arithmetic_interpretation,
    value_translateArithmetic i (A.toModel Y g).property,
    value_translateArithmetic i (A.toModel Y g).property]

/-- Proposition 7.9(4) for the actual locally free model. The original
all-test Law condition is equivalent to its translation on the target. -/
theorem satisfiesLaw_interpretation_iff (L : PolynomialLaw k S.signature Δ s) :
    (A.interpretationPullback i).str.SatisfiesLaw c L ↔
      A.str.SatisfiesLaw c (translateArithmeticLaw i L) := by
  apply forall_congr'
  intro Y
  exact forall_congr' fun g => satisfies_interpretation_iff i A c g L

end SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels
