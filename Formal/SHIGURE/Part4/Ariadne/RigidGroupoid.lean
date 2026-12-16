import Formal.SHIGURE.Part4.Ariadne.RigidData
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.NatIso

/-! # Strict diagram comparisons in Proposition 11.5a

## Implementation notes

Compose and invert the underlying natural isomorphisms. At a vertex,
the projection functor preserves composition and carries the inverse
component to the inverse of the projected component. On the fixed
vertices the same argument applies directly in the source category.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells V} {R : Selection p q X} {L : Layout K} {S : Set L.Candidate} {H : Frame K R}

/-- Proposition 11.5a API. A strict comparison is determined by its natural isomorphism. -/
@[ext] theorem RigidIso.ext {A B : Rigid H L S} {f g : RigidIso A B}
    (h : f.iso = g.iso) : f = g := by
  obtain ⟨a, _, _⟩ := f
  obtain ⟨b, _, _⟩ := g
  change a = b at h
  subst b
  rfl

/-- Proposition 11.5a. Strict completions form a groupoid with all vertical
natural isomorphisms that restrict to identities on the fixed vertices. -/
instance Rigid.groupoid : Groupoid (Rigid H L S) where
  Hom := RigidIso
  id A :=
    { iso := Iso.refl A.diagram
      vertical := fun x => p.map_id (X x)
      fixed := fun _ _ => rfl }
  comp f g :=
    { iso := f.iso ≪≫ g.iso
      vertical := fun x =>
        (p.map_comp (f.iso.hom.app (Shape.vertex K x)) (g.iso.hom.app (Shape.vertex K x))).trans
          ((congrArg₂ (· ≫ ·) (f.vertical x) (g.vertical x)).trans (Category.id_comp _))
      fixed := fun x hx =>
        (congrArg₂ (· ≫ ·) (f.fixed x hx) (g.fixed x hx)).trans (Category.id_comp _) }
  id_comp f := RigidIso.ext (Iso.refl_trans f.iso)
  comp_id f := RigidIso.ext (Iso.trans_refl f.iso)
  assoc f g h := RigidIso.ext (Iso.trans_assoc f.iso g.iso h.iso)
  inv f :=
    { iso := f.iso.symm
      vertical := fun x =>
        (Iso.inv_eq_inv (p.mapIso (f.iso.app (Shape.vertex K x))) (Iso.refl (p.obj (X x)))).mpr
          (f.vertical x)
      fixed := fun x hx =>
        (Iso.inv_eq_inv (f.iso.app (Shape.vertex K x)) (Iso.refl (X x))).mpr (f.fixed x hx) }
  inv_comp f := RigidIso.ext (Iso.symm_self_id f.iso)
  comp_inv f := RigidIso.ext (Iso.self_symm_id f.iso)

/-- Proposition 11.5a API. Reduce the identity comparison to the identity of diagrams. -/
@[simp] theorem RigidIso.id_iso (A : Rigid H L S) :
    RigidIso.iso (𝟙 A) = Iso.refl A.diagram := rfl

variable {A A' A'' : Rigid H L S}

/-- Proposition 11.5a API. Reduce a composite comparison to natural isomorphism composition. -/
@[simp] theorem RigidIso.comp_iso (f : A ⟶ A') (g : A' ⟶ A'') :
    (f ≫ g).iso = f.iso ≪≫ g.iso := rfl

/-- Proposition 11.5a API. Project the chosen groupoid inverse to the inverse isomorphism. -/
theorem RigidIso.inv_iso (f : A ⟶ A') : (Groupoid.inv f).iso = f.iso.symm := rfl

/-- Proposition 11.5a API. Reduce the categorical inverse to the inverse natural isomorphism. -/
@[simp] theorem RigidIso.category_inv_iso (f : A ⟶ A') :
    (CategoryTheory.inv f).iso = f.iso.symm := by
  rw [← Groupoid.inv_eq_inv, RigidIso.inv_iso]

end SHIGURE.Ariadne
