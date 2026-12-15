import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientCriterion
import Formal.SHIGURE.Part4.HomologicalFoundations.RationalExamples

/-! # The origin and its first infinitesimal neighbourhood (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing

/-- The origin with its reduced structure passes the presentation criterion. -/
theorem reduced_origin_regular :
    ↑(Module.finrank (ResidueField (ResidueField origin))
      (CotangentSpace (ResidueField origin))) = ringKrullDim (ResidueField origin) := by
  apply (regular_quotient_iff (residue origin) (residue_surjective)
    (polynomial_local_regular (fun _ : Unit => (0 : ℚ)) origin)).mpr
  rw [ker_residue, pow_two, inf_eq_right.mpr Ideal.mul_le_left]

/-- The square of the maximal ideal has a nonzero element but every
relation in it has zero linear part. Nakayama rules out the equality. -/
theorem square_origin_failure :
    (maximalIdeal origin ^ 2) ⊓ maximalIdeal origin ^ 2 ≠
      maximalIdeal origin * (maximalIdeal origin ^ 2) := by
  rw [inf_idem]
  intro he
  have hz := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
    (maximalIdeal origin) (maximalIdeal origin ^ 2) (IsNoetherian.noetherian _) he.le
    (jacobson_eq_maximalIdeal _ bot_ne_top).ge
  have hm : parameter ∈ maximalIdeal origin := by
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff origin
      (pointIdeal (fun _ : Unit => (0 : ℚ))) _).mpr
    exact MvPolynomial.aeval_X _ _
  have hp : parameter ^ 2 ∈ maximalIdeal origin ^ 2 := Ideal.pow_mem_pow hm 2
  rw [hz, Ideal.mem_bot] at hp
  have h := ((RingTheory.Sequence.isRegular_cons_iff _ _ _).mp parameter_regular).1
  have hn := eq_zero_of_pow_eq_zero hp
  have heq : (0 : origin) = 1 := h (by simp [hn])
  exact zero_ne_one heq

/-- A quotient presentation at the origin failing the intersection
test cannot define a regular local ring. -/
private theorem not_regular_of_failure (I : Ideal origin) [IsLocalRing (origin ⧸ I)]
    (hf : I ⊓ maximalIdeal origin ^ 2 ≠ maximalIdeal origin * I) :
    ↑(Module.finrank (ResidueField (origin ⧸ I)) (CotangentSpace (origin ⧸ I))) ≠
      ringKrullDim (origin ⧸ I) := by
  intro h
  have he := (regular_quotient_iff (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (polynomial_local_regular (fun _ : Unit => (0 : ℚ)) origin)).mp h
  rw [Ideal.mk_ker] at he
  exact hf he

/-- The first infinitesimal neighbourhood of the origin is not regular. -/
theorem thickened_origin_not_regular :
    let I := maximalIdeal origin ^ 2
    ∃ _ : IsLocalRing (origin ⧸ I),
      ↑(Module.finrank (ResidueField (origin ⧸ I)) (CotangentSpace (origin ⧸ I))) ≠
        ringKrullDim (origin ⧸ I) := by
  intro I
  letI : Nontrivial (origin ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal origin).ne_top
      (by unfold I; rw [pow_two]; exact Ideal.mul_le_left))
  letI : IsLocalRing (origin ⧸ I) :=
    .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  exact ⟨inferInstance, not_regular_of_failure I square_origin_failure⟩

end SHIGURE.RationalPoint
