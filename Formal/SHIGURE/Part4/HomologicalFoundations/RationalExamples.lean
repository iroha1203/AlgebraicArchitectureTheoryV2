import Formal.SHIGURE.Part4.HomologicalFoundations.RationalQuotient

/-! # A regular parameter and a zero equation on the affine line (C.2) -/

noncomputable section
namespace SHIGURE.RationalPoint
open MvPolynomial RingTheory Sequence

/-- The local ring at the origin of the rational affine line. -/
abbrev origin := Localization.AtPrime (pointIdeal (fun _ : Unit => (0 : ℚ)))

/-- The coordinate function in the local ring at the origin. -/
def parameter : origin := algebraMap (MvPolynomial Unit ℚ) origin (X ())

/-- The coordinate cuts the origin out regularly. -/
theorem parameter_regular : IsRegular origin [parameter] := by
  have hm : parameter ∈ IsLocalRing.maximalIdeal origin := by
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff origin
      (pointIdeal (fun _ : Unit => (0 : ℚ))) (X ())).mpr
    exact aeval_X _ _
  have hn : parameter ≠ 0 := by
    intro he
    apply X_ne_zero (R := ℚ) ()
    apply IsLocalization.injective origin
      (pointIdeal (fun _ : Unit => (0 : ℚ))).primeCompl_le_nonZeroDivisors
    rw [map_zero]
    exact he
  apply (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
    (fun r hr => (List.mem_singleton.mp hr).symm ▸ hm)).mpr
  rw [isWeaklyRegular_cons_iff]
  exact ⟨mul_right_injective₀ hn, IsWeaklyRegular.nil _ _⟩

/-- One regular equation cuts dimension to zero. The zero equation
fails regularity and leaves the same one-dimensional local ring. -/
theorem origin_contrast :
    ringKrullDim (origin ⧸ Ideal.ofList [parameter]) = 0 ∧
    ¬ IsRegular origin [(0 : origin)] ∧
    ringKrullDim (origin ⧸ Ideal.ofList [(0 : origin)]) = 1 := by
  have hd := regular_dimension (fun _ : Unit => (0 : ℚ)) [parameter] parameter_regular
  refine ⟨by simpa using hd.2, ?_, ?_⟩
  · intro h
    have he := ((isRegular_cons_iff _ _ _).mp h).1
    have hne : (0 : origin) = 1 := he (by simp)
    exact zero_ne_one hne
  · have hz : Ideal.ofList [(0 : origin)] = ⊥ := by simp [Ideal.ofList_cons]
    rw [hz, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot origin)]
    simpa using local_dimension (fun _ : Unit => (0 : ℚ)) origin

end SHIGURE.RationalPoint
