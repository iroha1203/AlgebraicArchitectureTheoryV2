import Formal.SHIGURE.Part4.Ariadne.FaceQuotientData

/-! # The third isomorphism theorem on the original face space -/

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

variable (fin : K.IsFinite)

include fin in
/-- The full candidate sum is precisely the projection of the full
image. Finiteness enters through the sum over named candidates. -/
theorem full_sum :
    available k L R lin Set.univ =
      (LinearMap.range (globalD1 k lin L.P)).map (project k L R lin) := by
  rw [available_eq k L R lin fin, full_image]

/-- Theorem 11.8. The two orders of elimination yield canonically
isomorphic quotients of the same relative face space. -/
def comparison (fin : K.IsFinite) : Twice k L R lin ≃ₗ[k] Faces k L R lin :=
  (Submodule.quotEquivOfEq _ _ (full_sum k L R lin fin)).trans
    (Submodule.quotientQuotientEquivQuotient _ _ (contained k L R lin))

/-- The comparison sends every twice projected face cochain to its
original class, without changing the representative. -/
theorem representative (x : G2 k L.P R) :
    comparison k L R lin fin ((available k L R lin Set.univ).mkQ (project k L R lin x)) =
      (LinearMap.range (globalD1 k lin L.P)).mkQ x := rfl

end SHIGURE.Ariadne.FaceQuotient
