import Formal.SHIGURE.Part6.RepairObservation.Effective.Cokernel

/-! # Extracting a dual certificate from a failed solve

Section 21.2 and Proposition 21.9, fourth stage.

## Implementation notes

Scan the cokernel matrix on the right hand side. A failed row is a
specific linear combination of original equations and gives a dual
functional defined on the original output vector space. The construction
uses the saved row operations of the elimination in Lemma 19.6.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith
universe r
variable {K : Type r} [Field K] [DecidableEq K] {m n : ℕ} (A : Mat K m n)

/-- A row of the computed left transformation as a functional. -/
def functional (i : Fin (m - (fieldForm A).diag.rank)) : (Fin m → K) →ₗ[K] K where
  toFun y := (quotientMatrix A *ᵥ y) i
  map_add' y z := congrFun (Matrix.mulVec_add _ y z) i
  map_smul' a y := congrFun (Matrix.mulVec_smul _ a y) i

/-- The actual coefficients of the functional are those of a trailing
row in the computed left transformation. -/
theorem functional_apply (i) (y : Fin m → K) :
    functional A i y =
      (fieldForm A).change.left.val (trailing (fieldForm A).diag.rows i) ⬝ᵥ y := rfl

/-- Every trailing functional kills every correction. -/
theorem functional_comp (i) : (functional A i).comp A.mulVecLin = 0 := by
  apply LinearMap.ext
  intro x
  exact congrFun ((quotientMatrix_zero_iff A _).mpr ⟨x, rfl⟩) i

/-- The entire left kernel consists of linear combinations of the
computed trailing rows. The coefficients act on the computed coordinates
of the cokernel. This includes the case when there are no trailing rows. -/
theorem left_kernel_iff (ψ : (Fin m → K) →ₗ[K] K) :
    ψ.comp A.mulVecLin = 0 ↔
      ∃ χ : (Fin (m - (fieldForm A).diag.rank) → K) →ₗ[K] K,
        ψ = χ.comp (quotientMatrix A).mulVecLin := by
  constructor
  · intro h
    have kills : LinearMap.range A.mulVecLin ≤ LinearMap.ker ψ := by
      rintro _ ⟨x, rfl⟩
      exact LinearMap.congr_fun h x
    let p := (LinearMap.range A.mulVecLin).liftQ ψ kills
    refine ⟨p.comp (quotientEquiv A).symm.toLinearMap, LinearMap.ext fun y => ?_⟩
    change ψ y = p ((quotientEquiv A).symm (quotientEquiv A (Submodule.Quotient.mk y)))
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · rintro ⟨χ, rfl⟩
    apply LinearMap.ext
    intro x
    change χ (quotientMatrix A *ᵥ (A *ᵥ x)) = 0
    rw [(quotientMatrix_zero_iff A _).mpr ⟨x, rfl⟩, map_zero]

variable (b : Fin m → K)

/-- Return the first inconsistent row, interpreted as a dual functional. -/
def dual : Option ((Fin m → K) →ₗ[K] K) :=
  match scan (fun i => (quotientMatrix A *ᵥ b) i = 0) with
  | .inl _ => none
  | .inr i => some (functional A i.val)

/-- There is no inconsistent row exactly for soluble systems. -/
theorem dual_none_iff : dual A b = none ↔ ∃ x, A *ᵥ x = b := by
  rw [← quotientMatrix_zero_iff]
  unfold dual
  split
  · rename_i h _
    exact iff_of_true rfl (funext h)
  · rename_i i _
    exact iff_of_false (by simp) (fun h => i.property (congrFun h i.val))

/-- The returned functional is a certificate on the original equation. -/
theorem dual_some {ψ} (h : dual A b = some ψ) :
    ψ.comp A.mulVecLin = 0 ∧ ψ b ≠ 0 := by
  unfold dual at h
  split at h
  · contradiction
  · rename_i i _
    exact Option.some.inj h ▸ And.intro (functional_comp A i.val) i.property

/-- A failed field solve always yields such an explicit certificate. -/
theorem dual_of_failure (h : (fieldForm A).solve b = none) :
    ∃ ψ, dual A b = some ψ ∧ ψ.comp A.mulVecLin = 0 ∧ ψ b ≠ 0 := by
  cases he : dual A b with
  | none => exact (((fieldForm A).solve_none_iff _).mp h ((dual_none_iff A b).mp he)).elim
  | some ψ => exact ⟨ψ, rfl, dual_some A b he⟩

end SHIGURE.Correction.Effective
