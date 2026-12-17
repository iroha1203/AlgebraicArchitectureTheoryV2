import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorTransport

/-! # Identity subdivision of an actual edge in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

/-- Every edge of every frame admits the subdivision placing the
source object at the fresh vertex. No assumption on face comparisons
is needed to use the frame's edge bijectivity. -/
def unitFactor (H : Frame K R) (e : Edge V) : Factor R e where
  middle := X e.1
  left := 𝟙 _
  right := R.base e
  comp := Category.id_comp _
  strongLeft := Strong.iso _ (Iso.refl _)
  strongRight := R.base_strong e
  lowerLeft := by rw [p.map_id]; exact Strong.iso _ (Iso.refl _)
  lowerRight := R.base_projected e
  bijLeft := id_transport p _ _
  bijRight := (edge_bijective_iff R e).mp (H.bijective e)

/-- The old operation remains the second factor, with its actual lift. -/
theorem unitFactor_right (H : Frame K R) (e : Edge V) :
    (unitFactor H e).right = R.base e := rfl

end SHIGURE.Ariadne.Subdivision
