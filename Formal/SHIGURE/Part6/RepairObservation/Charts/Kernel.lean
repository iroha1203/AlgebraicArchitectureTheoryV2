import Formal.SHIGURE.Part6.RepairObservation.Charts.Rank

/-! # The decision rank calculation in Theorem 21.12

## Implementation notes

Projection of the image of K onto the observation rows has image exactly the
image of Q. Projection of its kernel onto the defect rows is injective. Its
image is the sum of the image of the differential and the invisible input
terms. We use rank and nullity on the first projection, keeping both actual
subspaces so the equality criterion is a statement about the given matrices.
-/

noncomputable section

namespace SHIGURE.RepairCharts.Equations

open Matrix LinearMap Module

variable {I : Type*} {N : Type*} {P : Type*} {H : Type*} {J : Type*}
variable {k : Type*} [Field k] (E : Equations k I N P H J) [Fintype H] [Fintype N]

/-- Projection onto the second component of the image of K in (21.10). -/
def project : LinearMap.range E.K.mulVecLin →ₗ[k] (I ⊕ J → k) where
  toFun x := x.val ∘ Sum.inr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The image of the projection is exactly the image of Q. -/
theorem project_range : LinearMap.range E.project = LinearMap.range E.Q.mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨⟨z, x, hx⟩, rfl⟩
    change E.K *ᵥ x = z at hx
    change ∃ w, E.Q *ᵥ w = z ∘ Sum.inr
    rw [← hx, K_mulVec]
    exact ⟨x ∘ Sum.inr, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨_, Sum.elim 0 v, E.K_mulVec (Sum.elim 0 v)⟩, rfl⟩

/-- On the kernel of the projection, the first component is the full
remaining information. -/
def defect : LinearMap.ker E.project →ₗ[k] (P → k) where
  toFun x := x.val.val ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The first component identifies the kernel with a subspace of defects. -/
theorem defect_injective : Function.Injective E.defect := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  cases i with
  | inl i => exact congrFun h i
  | inr i =>
    have hx : E.project x.val = 0 := x.property
    have hy : E.project y.val = 0 := y.property
    exact congrFun (hx.trans hy.symm) i

/-- The kernel in Theorem 21.12 is precisely im D + B(ker Q). -/
theorem defect_range : LinearMap.range E.defect =
    LinearMap.range E.D.mulVecLin ⊔ (LinearMap.ker E.Q.mulVecLin).map E.B.mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨⟨⟨z, x, hx⟩, hq⟩, rfl⟩
    change E.K *ᵥ x = z at hx
    change z ∘ Sum.inr = (0 : I ⊕ J → k) at hq
    change z ∘ Sum.inl ∈ _
    rw [← hx, K_mulVec] at hq ⊢
    exact Submodule.mem_sup.mpr ⟨_, ⟨x ∘ Sum.inl, rfl⟩, _, ⟨x ∘ Sum.inr, hq, rfl⟩, rfl⟩
  · intro z hz
    obtain ⟨_, ⟨h, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨⟨⟨_, Sum.elim h v, E.K_mulVec (Sum.elim h v)⟩, hv⟩, rfl⟩

/-- The full decision block rank formula of Theorem 21.12. -/
theorem K_rank : E.K.rank = E.Q.rank +
    finrank k ↥(LinearMap.range E.D.mulVecLin ⊔
      (LinearMap.ker E.Q.mulVecLin).map E.B.mulVecLin) := by
  have h := E.project.finrank_range_add_finrank_ker
  rw [E.project_range, ← LinearMap.finrank_range_of_inj E.defect_injective, E.defect_range] at h
  exact h.symm

/-- Equation (21.11), the kernel condition for sufficiency of a decision.
Only the known and queried equations enter the test for an invisible vector. -/
theorem decision_iff :
    (∀ w, E.L *ᵥ w = 0 → E.O *ᵥ w = 0 → ∃ h, E.D *ᵥ h = E.B *ᵥ w) ↔
      E.K.rank = E.D.rank + E.Q.rank := by
  let U := LinearMap.range E.D.mulVecLin
  let V := (LinearMap.ker E.Q.mulVecLin).map E.B.mulVecLin
  rw [E.K_rank, add_comm E.D.rank, Nat.add_left_cancel_iff]
  change _ ↔ finrank k ↥(U ⊔ V) = finrank k U
  constructor
  · intro h
    have hv : V ≤ U := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨hl, ho⟩ := (E.Q_zero w).mp hw
      exact h w hl ho
    rw [sup_eq_left.mpr hv]
  · intro h w hl ho
    have he : U = U ⊔ V := Submodule.eq_of_le_of_finrank_eq le_sup_left h.symm
    have hv : V ≤ U := sup_eq_left.mp he.symm
    exact hv ⟨w, (E.Q_zero w).mpr ⟨hl, ho⟩, rfl⟩

end SHIGURE.RepairCharts.Equations
