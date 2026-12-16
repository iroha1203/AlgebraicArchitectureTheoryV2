import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkSurjection
import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianPolynomial

/-! # Cotangent dimension computed from a local presentation (Theorem 12.4) -/

noncomputable section
namespace SHIGURE.FirstOrder
open MvPolynomial RationalPoint IsLocalRing
variable {k ι J : Type*} [Field k] [Fintype ι] [Finite J] (x : ι → k)
  {S : Type*} [CommRing S] [IsLocalRing S] [Algebra k S]
  [Algebra (Ambient x) S] [IsScalarTower k (Ambient x) S]
  (hs : Function.Surjective (algebraMap (Ambient x) S)) (f : J → MvPolynomial ι k)
  (he : localIdeal x (Ideal.span (Set.range f)) = RingHom.ker (algebraMap (Ambient x) S))

include hs he in
/-- No regular sequence is needed for this dimension computation.
The row rank is subtracted once, regardless of the size of the presentation. -/
theorem cotangent_dimension :
    Module.finrank (ResidueField S) (CotangentSpace S) + (jacobian x f).rank = Nat.card ι := by
  have hf (i) : aeval x (f i) = 0 := by
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff (Ambient x) (pointIdeal x) (f i)).mp
    apply kernel_le_maximal _ hs
    rw [← he]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i))
  have h := (toFiber x hs).finrank_range_add_finrank_ker
  rw [ker_toFiber x hs f hf he, LinearMap.range_eq_top.mpr (surjective_toFiber x hs),
    finrank_top, Module.finrank_pi] at h
  let e := RingEquiv.ofBijective _ (residue_bijective (local_evaluation x (Ambient x)) hs)
  have heq : Module.finrank k (CotangentSpace S) =
      Module.finrank (ResidueField S) (CotangentSpace S) := by
    let b := Module.Free.chooseBasis k (CotangentSpace S)
    refine (Module.finrank_eq_nat_card_basis b).trans
      (Module.finrank_eq_nat_card_basis (b.mapCoeffs e ?_)).symm
    intro a v
    change algebraMap k (ResidueField S) a • v = a • v
    rw [IsScalarTower.algebraMap_apply k S, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul]
  rw [Matrix.rank_eq_finrank_span_row, Nat.card_eq_fintype_card, ← heq]
  exact h

end SHIGURE.FirstOrder
