import Formal.SHIGURE.Part4.Ariadne.DemandSupport

/-! # Recovering the permitted image from the quotient in Theorem 11.8 -/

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

/-- The obstruction projection kills exactly the image of the always allowed edges. -/
theorem ker_project :
    LinearMap.ker (project k L R lin) = LinearMap.range (D k L R lin) :=
  Submodule.ker_mkQ (LinearMap.range (D k L R lin))

/-- Theorem 11.8. Every scope contains the always allowed corrections,
so membership in its image can be tested after projection. -/
theorem project_mem_iff (S : Set L.Candidate) (v : G2 k L.P R) :
    project k L R lin v ∈ (image k L R lin S).map (project k L R lin) ↔
      v ∈ image k L R lin S := by
  have h : LinearMap.ker (project k L R lin) ≤ image k L R lin S := by
    rw [ker_project]
    exact always_le k L R lin S
  rw [← Submodule.mem_comap, Submodule.comap_map_eq_self h]

end SHIGURE.Ariadne.Demand
