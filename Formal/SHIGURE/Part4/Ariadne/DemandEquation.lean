import Formal.SHIGURE.Part4.Ariadne.DemandMaps
import Formal.SHIGURE.Part4.Ariadne.DemandSplit

/-! # The block equation and its projection in Theorem 11.8 -/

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

variable [Fintype L.Candidate]

/-- Theorem 11.8. Split the original differential into D and the
individual candidate maps, without choosing coordinates. -/
theorem equation (h : G1 k L.P R) :
    globalD1 k lin L.P h = D k L R lin (rest k L R h) +
      ∑ d, contribution k L R lin d (h.val d.val) := by
  have eq : h = (rest k L R h).val + insertAll k L R (fun d => h.val d.val) :=
    (sub_add_cancel _ _).symm
  exact (congrArg (globalD1 k lin L.P) eq).trans (by
    rw [map_add, insertAll, map_sum]
    rfl)

/-- The quotient removes the always allowed term and retains
exactly the named candidate contributions. -/
theorem projected (h : G1 k L.P R) :
    project k L R lin (globalD1 k lin L.P h) = ∑ d, B k L R lin d (h.val d.val) := by
  have hz : project k L R lin (D k L R lin (rest k L R h)) = 0 := by
    rw [project, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨_, rfl⟩
  rw [equation k L R lin h, map_add, hz, zero_add, map_sum]
  rfl

end SHIGURE.Ariadne.Demand
