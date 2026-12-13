import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTranslation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationPullback

/-! # Reindexing Laws along the actual free model pullback -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open RealizationFamilies

/-- Test an original Law over all coefficient algebras. -/
theorem NaturalStructure.satisfiesLaw_iff_forall {k R : Type u} [CommRing k] [CommRing R]
    {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial]
    {rank : sig.SortType → ℕ} {Γ : List sig.SortType} {s : sig.SortType}
    (A : NaturalStructure R sig rank) (c : k →+* R) (L : PolynomialLaw k sig Γ s) :
    A.satisfiesLaw c L ↔
      ∀ (U : Type u) [CommRing U] [Algebra R U], (A.arithmetic c U).Satisfies L := Iff.rfl

end SHIGURE.PolynomialRealizations

namespace SHIGURE.PolynomialRealizations.NaturalModel

open RealizationFamilies

variable {k R : Type u} [CommRing k] [CommRing R] {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ} (i : Interpretation S T)
  (A : NaturalModel R T rank) (c : k →+* R)
  {Γ : List S.signature.SortType} {s : S.signature.SortType}

/-- The identity on tuples compares free reindexing with the actual native interpretation. -/
private def evaluationComparison (U : Type u) [CommRing U] [Algebra R U] :
    StructureMap ((A.interpretationPullback i).val.toStructure U)
      (i.pullback.obj (A.evaluate U)).obj where
  onSort _ := id
  total_comm f xs := by
    funext j
    change (i.pullback.obj (A.evaluate U)).obj.total f
      ((assignmentCoordinatesEquiv (rank ∘ i.onSort) U _).symm
        (assignmentCoordinatesEquiv (rank ∘ i.onSort) U _ xs)) j = _
    rw [Equiv.symm_apply_apply]
    rfl
  quantity_comm q xs := by
    funext j
    change (i.pullback.obj (A.evaluate U)).obj.quantity q
      ((assignmentCoordinatesEquiv (rank ∘ i.onSort) U _).symm
        (assignmentCoordinatesEquiv (rank ∘ i.onSort) U _ xs)) j = _
    rw [Equiv.symm_apply_apply]
    rfl
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- Evaluation in a free pulled model reads exactly the translated polynomial on each input. -/
theorem arithmetic_interpretation (U : Type u) [CommRing U] [Algebra R U]
    (x : Assignment (fun t => Fin (rank (i.onSort t)) → U) Γ)
    (p : PolynomialTerm k S.signature Γ s) :
    ((A.interpretationPullback i).val.arithmetic c U).value x p =
      (A.val.arithmetic c U).value (x.mapSorts i.onSort) (translateArithmetic i p) := by
  rw [value_translateArithmetic i (A.evaluate U).property]
  exact CarrierArithmetic.value_map _ _ (evaluationComparison i A U)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) x p

/-- Proposition 7.9(4) for the original free semantics and the full Law syntax. -/
theorem satisfiesLaw_interpretation_iff (L : PolynomialLaw k S.signature Γ s) :
    (A.interpretationPullback i).val.satisfiesLaw c L ↔
      A.val.satisfiesLaw c (translateArithmeticLaw i L) := by
  rw [NaturalStructure.satisfiesLaw_iff_forall, NaturalStructure.satisfiesLaw_iff_forall]
  refine forall_congr' fun U => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [satisfies_translateArithmeticLaw_iff i (A.evaluate U).property]
  apply forall_congr'
  intro x
  rw [arithmetic_interpretation, arithmetic_interpretation,
    value_translateArithmetic i (A.evaluate U).property, value_translateArithmetic i (A.evaluate U).property]

end SHIGURE.PolynomialRealizations.NaturalModel
