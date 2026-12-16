import Formal.SHIGURE.Part4.Ariadne.MovedData

/-! # The groupoid of recorded changes in Proposition 11.5a

## Implementation notes

Compose and invert both components of a comparison. Pasting the squares
uses functoriality of the strict diagram construction. Keeping the diagram
component explicit makes its composition law available by projection.
Uniqueness follows by cancelling the recorded change of identification.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells V} {R : Selection p q X} {L : Layout K} {S : Set L.Candidate} {H : Frame K R}

section
variable {A A' A'' : Repair H L S}

/-- Proposition 11.5a API. The strict diagram of an identity reidentification
has the identity natural isomorphism. -/
theorem Reident.rigid_id_iso (A : Repair H L S) :
    (Reident.rigid (𝟙 A)).iso = Iso.refl A.rigid.diagram :=
  congrArg RigidIso.iso ((rigidFunctor H L S).map_id A)

/-- Proposition 11.5a API. The strict diagram construction preserves the
composite used in pasting two comparison squares. -/
theorem Reident.rigid_comp_iso (f : A ⟶ A') (g : A' ⟶ A'') :
    (f ≫ g).rigid.iso = f.rigid.iso ≪≫ g.rigid.iso :=
  congrArg RigidIso.iso ((rigidFunctor H L S).map_comp f g)

/-- Proposition 11.5a API. Reversing a reidentification reverses the
corresponding natural isomorphism in the strict diagram. -/
theorem Reident.rigid_inv_iso (f : A ⟶ A') :
    (Groupoid.inv f).rigid.iso = f.rigid.iso.symm := by
  rw [Groupoid.inv_eq_inv]
  exact (congrArg RigidIso.iso ((rigidFunctor H L S).map_inv f)).trans
    (RigidIso.category_inv_iso f.rigid)

end

/-- Proposition 11.5a. The square determines the diagram comparison uniquely
from the reidentification of the original repairs. -/
@[ext] theorem MovedHom.ext {A B : Moved H L S} {f g : MovedHom A B}
    (h : f.beta = g.beta) : f = g := by
  obtain ⟨b, c, hc⟩ := f
  obtain ⟨b', c', hc'⟩ := g
  change b = b' at h
  subst b'
  have e : c = c' := by
    rw [← Iso.symm_self_id_assoc A.changeIso c, hc, ← hc', Iso.symm_self_id_assoc]
  subst c'
  rfl

/-- Proposition 11.5a. Triples with a recorded change of identification form
a groupoid under componentwise composition and inversion of comparisons. -/
instance Moved.groupoid : Groupoid (Moved H L S) where
  Hom := MovedHom
  id A :=
    { beta := 𝟙 A.original
      gamma := Iso.refl A.shownDiagram.diagram
      square := by rw [Reident.rigid_id_iso, Iso.refl_trans, Iso.trans_refl] }
  comp f g :=
    { beta := f.beta ≫ g.beta
      gamma := f.gamma ≪≫ g.gamma
      square := by
        rw [Reident.rigid_comp_iso, ← Iso.trans_assoc, f.square, Iso.trans_assoc,
          g.square, Iso.trans_assoc] }
  id_comp f := MovedHom.ext (Category.id_comp f.beta)
  comp_id f := MovedHom.ext (Category.comp_id f.beta)
  assoc f g h := MovedHom.ext (Category.assoc f.beta g.beta h.beta)
  inv {A B} f :=
    { beta := Groupoid.inv f.beta
      gamma := f.gamma.symm
      square := by
        rw [Reident.rigid_inv_iso, ← Iso.symm_self_id_assoc f.beta.rigid.iso B.changeIso,
          ← f.square, Iso.trans_assoc, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] }
  inv_comp f := MovedHom.ext (Groupoid.inv_comp f.beta)
  comp_inv f := MovedHom.ext (Groupoid.comp_inv f.beta)

variable {A A' A'' : Moved H L S}

/-- Proposition 11.5a API. Reduce the identity to the identity of the repair. -/
@[simp] theorem MovedHom.id_beta (A : Moved H L S) :
    MovedHom.beta (𝟙 A) = 𝟙 A.original := rfl

/-- Proposition 11.5a API. Reduce the identity to the identity of the displayed diagram. -/
@[simp] theorem MovedHom.id_gamma (A : Moved H L S) :
    MovedHom.gamma (𝟙 A) = Iso.refl A.shownDiagram.diagram := rfl

/-- Proposition 11.5a API. Reduce a composite to composition of reidentifications. -/
@[simp] theorem MovedHom.comp_beta (f : A ⟶ A') (g : A' ⟶ A'') :
    (f ≫ g).beta = f.beta ≫ g.beta := rfl

/-- Proposition 11.5a API. Reduce a composite to composition of diagram isomorphisms. -/
@[simp] theorem MovedHom.comp_gamma (f : A ⟶ A') (g : A' ⟶ A'') :
    (f ≫ g).gamma = f.gamma ≪≫ g.gamma := rfl

/-- Proposition 11.5a API. The chosen inverse uses the inverse reidentification. -/
theorem MovedHom.inv_beta (f : A ⟶ A') :
    (Groupoid.inv f).beta = Groupoid.inv f.beta := rfl

/-- Proposition 11.5a API. The chosen inverse reverses the displayed isomorphism. -/
theorem MovedHom.inv_gamma (f : A ⟶ A') :
    (Groupoid.inv f).gamma = f.gamma.symm := rfl

/-- Proposition 11.5a API. Reduce the categorical inverse to the inverse on repairs. -/
@[simp] theorem MovedHom.category_inv_beta (f : A ⟶ A') :
    (CategoryTheory.inv f).beta = CategoryTheory.inv f.beta := by
  rw [← Groupoid.inv_eq_inv f, MovedHom.inv_beta, Groupoid.inv_eq_inv]

/-- Proposition 11.5a API. Reduce the categorical inverse to the inverse on diagrams. -/
@[simp] theorem MovedHom.category_inv_gamma (f : A ⟶ A') :
    (CategoryTheory.inv f).gamma = f.gamma.symm := by
  rw [← Groupoid.inv_eq_inv, MovedHom.inv_gamma]

end SHIGURE.Ariadne
