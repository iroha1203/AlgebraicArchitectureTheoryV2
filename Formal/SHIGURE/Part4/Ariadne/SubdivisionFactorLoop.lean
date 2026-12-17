import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorPath

/-! # Splitting with two inverse operations in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Loop
open ReferenceExample
variable {G : Type w} [CommGroup G]
local notation "pt" => CategoryTheory.SingleObj.star G

/-- A group element is an invertible arrow on the unique object. -/
def iso (g : G) : pt ≅ pt :=
  ⟨g, g⁻¹, inv_mul_cancel g, mul_inv_cancel g⟩

/-- Transport over this one-object commutative group fixes the
kernel elements, even for a nonidentity arrow. -/
theorem bij (g : G) (h : Strong (ReferenceExample.p G) (iso g).hom) :
    Function.Bijective (Strong.transport h) := by
  have hi : ⇑(Strong.transport h) = id := by
    funext a
    apply Strong.cancel_vertical h
    rw [Strong.transport_spec]
    exact @mul_comm G _ g (arrow a)
  rw [hi]
  exact Function.bijective_id

/-- Split one reference identity as a loop followed by its inverse. -/
def split (g : G) (a : Edge (Quiver.SingleObj Bool)) : Factor (selection G) a where
  middle := pt
  left := (iso g).hom
  right := (iso g⁻¹).hom
  comp := (show (iso g).hom ≫ (iso g⁻¹).hom = 𝟙 pt from inv_mul_cancel g).trans
    (base_eq_id G a).symm
  strongLeft := Strong.iso _ (iso g)
  strongRight := Strong.iso _ (iso g⁻¹)
  lowerLeft := Strong.iso _ (Iso.refl pt)
  lowerRight := Strong.iso _ (Iso.refl pt)
  bijLeft := bij g _
  bijRight := bij g⁻¹ _

/-- A single old loop with identity operation can pass through a
nonidentity first factor without changing its actual composite. -/
theorem nontrivial (g : G) (hg : g ≠ 1) (a : Edge (Quiver.SingleObj Bool)) :
    (split g a).selection.base (first a) ≠ 𝟙 pt ∧
      (split g a).selection.path (pair a) = 𝟙 pt := by
  rw [Factor.base_first, ← word_self, Factor.word_eq, base_eq_id]
  exact ⟨hg, rfl⟩

end Loop

end SHIGURE.Ariadne.Subdivision
