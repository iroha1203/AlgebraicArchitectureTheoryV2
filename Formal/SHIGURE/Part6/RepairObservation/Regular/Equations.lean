import Formal.SHIGURE.Part6.RepairObservation.Regular.Generation

/-! # Correctness of the selected columns of (21.9)

## Implementation notes

The column selector has a canonical extension by zero in the original
edge array. Evaluating it on standard coordinate vectors proves equality
with the selected matrix, including an empty permission set. Applying the
actual affine law test then gives both directions of the repair equation.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular
open Matrix Network
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {R U I N A J : Type*} [CommRing R] [CommRing U]
  (B : Layout K) (S : Set B.Candidate)

/-- No fixed edge is among the selected columns. -/
theorem fixed_disabled (e : Edge V) (he : e ∈ B.P.edges) : e ∉ enabled B S := by
  rintro (h | ⟨c,_,rfl⟩)
  · exact h.1 he
  · exact B.outside _ c.property he

/-- No forbidden candidate is among the selected columns. -/
theorem forbidden_disabled (c : B.Candidate) (hc : c ∉ S) : c.val ∉ enabled B S := by
  rintro (h | ⟨d,hd,hdc⟩)
  · exact B.disjoint c h
  · exact hc ((Subtype.ext hdc : d = c) ▸ hd)

/-- An edge absent from the selector is fixed or a forbidden candidate. -/
theorem disabled_cases (e : Edge V) (he : e ∉ enabled B S) :
    e ∈ B.P.edges ∨ ∃ c : B.Candidate, c ∉ S ∧ c.val = e := by
  by_cases h : e ∈ B.P.edges
  · exact .inl h
  rcases (B.partition e).mp h with ha | hc
  · exact (he (.inl ha)).elim
  · exact .inr ⟨⟨e,hc⟩, fun hs => he (.inr ⟨⟨e,hc⟩, hs, rfl⟩), rfl⟩

variable [DecidablePred (· ∈ enabled B S)]

/-- Extend the selected correction to every edge by zero. -/
def spread (R A : Type*) [CommRing R] :
    (Columns A B S → R) →ₗ[R] (Edge V → A → R) :=
  LinearMap.pi fun e => if he : e ∈ enabled B S then
    LinearMap.pi fun a => LinearMap.proj (⟨e,he⟩,a) else 0

/-- The selected correction is read back at exactly its original index. -/
theorem spread_apply (h : Columns A B S → R) (e : ↥(enabled B S)) (a : A) :
    spread B S R A h e.val a = h (e,a) := by
  simp [spread, e.property]

/-- The correction vanishes at every edge without a column. -/
theorem spread_zero (h : Columns A B S → R) (e : Edge V) (he : e ∉ enabled B S) :
    spread B S R A h e = 0 := by
  simp [spread, he]

/-- Specialization preserves the support and values of the chosen correction. -/
theorem map_spread (φ : R →+* U) (h : Columns A B S → R) :
    φ.toAddMonoidHom.compLeft A ∘ spread B S R A h = spread B S U A (φ ∘ h) := by
  funext e
  by_cases he : e ∈ enabled B S
  · funext a
    exact (congrArg φ (spread_apply B S h ⟨e,he⟩ a)).trans
      (spread_apply B S (φ ∘ h) ⟨e,he⟩ a).symm
  · rw [Function.comp_apply, spread_zero B S _ e he, spread_zero B S _ e he, map_zero]

variable [DecidableEq (Edge V)] [DecidableEq A]

/-- A selected standard column is the same standard column of the full
differential with the original edge name. -/
theorem spread_single (p : Columns A B S) :
    spread B S R A (Pi.single p 1) =
      LinearEquiv.curry R R (Edge V) A (Pi.single (p.1.val,p.2) 1) := by
  rcases p with ⟨⟨e,he⟩,a⟩
  funext d b
  change _ = (Pi.single (e,a) 1 : Edge V × A → R) (d,b)
  by_cases hd : d ∈ enabled B S
  · rw [spread_apply B S _ ⟨d,hd⟩]
    simp [Pi.single_apply]
  · have hn : d ≠ e := fun h => hd (h.symm ▸ he)
    rw [spread_zero B S _ d hd]
    simp [hn]

namespace Data
variable [Fintype A] [Fintype N] [DecidableEq N] [Fintype (Edge V)]
  [Fintype ↥(enabled B S)] (D : Data R I N A J K)

/-- The selected columns are the actual differential on the extended
edge labels, evaluated on all the named faces. -/
theorem selected_apply (h : Columns A B S → R) :
    LinearEquiv.curry R R K.F A ((D.equations B S).D *ᵥ h) =
      faceMap D.network.M K (spread B S R A h) := by
  let F := (LinearEquiv.curry R R K.F A).symm.toLinearMap.comp
    ((faceMap D.network.M K).comp (spread B S R A))
  have he : (D.equations B S).D = LinearMap.toMatrix' F := by
    ext i p
    rw [LinearMap.toMatrix'_apply]
    dsimp only [F, LinearMap.comp_apply]
    rw [spread_single]
    rfl
  rw [he, LinearMap.toMatrix'_mulVec]
  exact (LinearEquiv.curry R R K.F A).apply_symm_apply _

/-- The matrix equation means exactly cancellation of the signed defect. -/
theorem solution_iff (v : N → R) (h : Columns A B S → R) :
    (D.equations B S).D *ᵥ h = (D.equations B S).b + (D.equations B S).B *ᵥ v ↔
      faceMap D.network.M K (spread B S R A h) = -D.network.delta v := by
  rw [← (LinearEquiv.curry R R K.F A).injective.eq_iff, D.selected_apply B S, ← D.rhs_apply]
  rfl

/-- Over the coefficient ring itself this equation is equivalent to all
actual path laws after postcomposing by the computed translations. -/
theorem repaired_iff (aligned : D.Aligned) (v : N → R) (h : Columns A B S → R) :
    (D.equations B S).D *ᵥ h = (D.equations B S).b + (D.equations B S).B *ᵥ v ↔
      ∀ f a, D.network.compare v f (evaluate D.network.M
        (D.network.translations v + spread B S R A h) (K.left f) a) =
        evaluate D.network.M (D.network.translations v + spread B S R A h) (K.right f) a := by
  rw [D.solution_iff B S, D.network.corrected_iff aligned, D.network.delta_affine v,
    ← D.network.delta_zero, neg_add, LinearMap.neg_apply]

end Data
end SHIGURE.Ariadne.Regular
