import Formal.SHIGURE.Part4.Ariadne.DemandEquation
import Formal.SHIGURE.Part4.Ariadne.DemandPreimage
import Mathlib.Data.Fintype.OfMap

/-! # The quotient criterion for every permission set in Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.Demand
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)

variable (fin : K.IsFinite)
include fin

/-- For a finite presentation, the sum of the candidate images
is the projection of the original permitted image. -/
theorem available_eq (S : Set L.Candidate) :
    available k L R lin S = (image k L R lin S).map (project k L R lin) := by
  classical
  letI := fin.edges
  letI := Fintype.ofFinite L.Candidate
  apply le_antisymm
  · refine iSup_le fun d => iSup_le fun hd => ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨_, slot_mem k L R d hd a, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨h, hs, rfl⟩, rfl⟩
    rw [projected k L R lin h]
    refine Submodule.sum_mem _ fun d _ => ?_
    by_cases hd : d ∈ S
    · have le : LinearMap.range (B k L R lin d) ≤ available k L R lin S :=
        le_iSup_of_le d (le_iSup_of_le hd le_rfl)
      exact le ⟨_, rfl⟩
    · rw [hs d hd, map_zero]
      exact Submodule.zero_mem _

/-- Theorem 11.8. For linear transport on a finite presentation
with fixed faces, the same demand tests every permission set. -/
theorem repair_iff {H : Frame K R} (e : L.P.Fixed H) (S : Set L.Candidate) :
    Nonempty (Repair H L S) ↔ demand k L R lin e ∈ available k L R lin S := by
  rw [available_eq k L R lin fin, demand, project_mem_iff]
  exact repair_image k L R lin e S

end SHIGURE.Ariadne.Demand
