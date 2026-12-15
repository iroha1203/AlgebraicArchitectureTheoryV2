import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalAffine
import Formal.SHIGURE.Part4.HomologicalFoundations.RationalExamples

/-! # Testing dimension rigidity at the origin of a line (C.2) -/

namespace SHIGURE.RationalPoint

/-- At the origin, every quotient of dimension one has injective quotient map.
Killing the coordinate instead gives dimension zero and a noninjective map. -/
theorem regular_origin_contrast :
    (∀ I : Ideal origin, ringKrullDim (origin ⧸ I) = 1 →
      Function.Injective (Ideal.Quotient.mk I)) ∧
    ringKrullDim (origin ⧸ Ideal.ofList [parameter]) = 0 ∧
    ¬ Function.Injective (Ideal.Quotient.mk (Ideal.ofList [parameter])) := by
  have hd : ringKrullDim origin = 1 := by
    simpa using local_dimension (fun _ : Unit => (0 : ℚ)) origin
  refine ⟨fun I hi => injective_of_regular _ Ideal.Quotient.mk_surjective
    (polynomial_local_regular (fun _ : Unit => (0 : ℚ)) origin) (hi.trans hd.symm),
    origin_contrast.1, ?_⟩
  intro hinj
  have hp : parameter = 0 := by
    apply hinj
    rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have h := ((RingTheory.Sequence.isRegular_cons_iff _ _ _).mp parameter_regular).1
  have he : (0 : origin) = 1 := h (by simp [hp])
  exact zero_ne_one he

/-- The zero ideal realizes the same-dimension case. -/
theorem origin_quotient_bot :
    Function.Injective (Ideal.Quotient.mk (⊥ : Ideal origin)) := by
  apply regular_origin_contrast.1
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot origin)]
  simpa using local_dimension (fun _ : Unit => (0 : ℚ)) origin

end SHIGURE.RationalPoint
