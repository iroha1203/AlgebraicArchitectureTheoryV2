import Formal.SHIGURE.Part4.Ariadne.FaceQuotientSign

/-! # The full-scope test for the signed class in Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.FaceQuotient
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space Demand
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)

variable (H : Frame K R) (e : L.P.Fixed H)

/-- The original signed defect represents zero in the face quotient
exactly when full permission suffices for an actual repair. -/
theorem zero_iff :
    (LinearMap.range (globalD1 k lin L.P)).mkQ (-L.P.defect H e) = 0 ↔
      Nonempty (Repair H L Set.univ) := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ, repair_image k L R lin e, full_image]

end SHIGURE.Ariadne.FaceQuotient
