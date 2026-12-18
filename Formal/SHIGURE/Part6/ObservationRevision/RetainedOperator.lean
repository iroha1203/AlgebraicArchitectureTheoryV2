import Formal.SHIGURE.Part6.ObservationRevision.Revision
import Formal.SHIGURE.Part6.ObservationRevision.Recover
import Formal.SHIGURE.Part6.ObservationRevision.SmithSums

/-! # Reuse under a revision span (Theorem 19.7)

## Implementation notes

The two endpoints share the records identifying the operator. A
singleton image on those records states both uniqueness and attainment.
All assertions below are pointwise in an actual completion of either
endpoint. They allow other information, including an uncertain right-hand
side, to change. Provenance labels may differ without being part of the
matrix or the right-hand side.
-/

namespace SHIGURE.Observation.Presentation.Span
open Smith Matrix
universe u v
variable {σ : Signature.{u}} {F : Frame σ} {O T P Q : Presentation F}
  {R : Type v} [CommRing R] {m n : ℕ} {A : Mat R m n} {D : Arithmetic R}
  {op : World F → Mat R m n} (s : T.Span P Q) (keep : O.Adds T)
  (unique : op '' O.Comp = {A})
include s keep unique

omit [CommRing R] in
/-- The operator agrees with A on every completion of either side. -/
theorem operator_eq {w} (hw : w ∈ P.Comp ∪ Q.Comp) : op w = A := by
  have h : w ∈ O.Comp :=
    keep.subset (hw.elim (fun h => s.subsets.1 h) (fun h => s.subsets.2 h))
  exact Set.eq_of_mem_singleton (unique ▸ (show op w ∈ op '' O.Comp from ⟨w, h, rfl⟩))

/-- The same changes of basis, kernel and cokernel presentation work
before and after the revision. The quotient relation uses the same image. -/
theorem unchanged (f : Form D A) {w} (hw : w ∈ P.Comp ∪ Q.Comp) :
    f.change.left.val * op w * f.change.right.val = f.mat ∧
    LinearMap.ker (op w).mulVecLin = LinearMap.ker A.mulVecLin ∧
    LinearMap.range (op w).mulVecLin = LinearMap.range A.mulVecLin := by
  rw [s.operator_eq keep unique hw]
  exact ⟨f.change.equation, rfl, rfl⟩

/-- The same obstruction module serves both sides, with no choice of
a second reduction and the same action on each representative. -/
theorem common_coker [IsDomain R] (f : Form D A) {w} (hw : w ∈ P.Comp ∪ Q.Comp) :
    ∃ e : Coker (op w) ≃ₗ[R] f.Factors,
      ∀ b, e (Submodule.Quotient.mk b) = f.obstruction b := by
  rw [s.operator_eq keep unique hw]
  exact ⟨f.cokerEquiv, f.cokerEquiv_mk⟩

/-- Reconstruct the full fiber at any completion, even when the new
right-hand side depends on its as yet unresolved slots. -/
theorem all_solutions [IsDomain R] (f : Form D A) (rhs : World F → Fin m → R)
    {w} (hw : w ∈ P.Comp ∪ Q.Comp) (x : Fin n → R) :
    op w *ᵥ x = rhs w ↔ f.Consistent (rhs w) ∧ ∃ t, x = f.solution (rhs w) t := by
  rw [s.operator_eq keep unique hw, f.solve_iff]

/-- Specification of the executable update for a right-hand side b. -/
theorem recover_at [IsDomain R] [DecidableEq R] (f : Form D A) {w}
    (hw : w ∈ P.Comp ∪ Q.Comp) (b : Fin m → R) :
    (f.recover b = none ↔ ¬ ∃ x, op w *ᵥ x = b) ∧
    ∀ g, f.recover b = some g →
      Function.Injective g ∧ Set.range g = {x | op w *ᵥ x = b} := by
  rw [s.operator_eq keep unique hw]
  exact ⟨f.recover_none_iff b, fun _ => f.recover_spec b⟩

/-- When a change concerns only provenance, the right-hand side also
agrees. The entire fiber is then unchanged, even if empty. -/
theorem labels_only {w z} (hw : w ∈ P.Comp) (hz : z ∈ Q.Comp)
    (rhs : World F → Fin m → R) (hb : rhs w = rhs z) :
    {x | op w *ᵥ x = rhs w} = {x | op z *ᵥ x = rhs z} := by
  rw [s.operator_eq keep unique (Or.inl hw), s.operator_eq keep unique (Or.inr hz), hb]

end SHIGURE.Observation.Presentation.Span
