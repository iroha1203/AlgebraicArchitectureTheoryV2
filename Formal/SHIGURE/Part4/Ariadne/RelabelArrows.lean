import Formal.SHIGURE.Part4.Ariadne.RelabelVertex
import Formal.SHIGURE.Part4.Ariadne.RepairGroupoid

/-! # Full comparison on all reidentifications in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Relabel
open Rename
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
  {C : Comparison H H'} {L : Layout K} {M : Layout K'}
variable (D : Marking C L M) (S : Set L.Candidate)

/-- Package a morphism with its actual vertex labels and both
conditions on them, before changing the presentation. -/
def labels {S : Set L.Candidate} (A B' : Repair H L S) :
    (A ⟶ B') ≃ {b : ∀ x, Vertical p (X x) //
      (∀ x ∈ L.P.vertices, b x = 1) ∧
      ∀ a : Edge V, A.op a ≫ arrow (b a.2.1) = arrow (b a.1) ≫ B'.op a} where
  toFun f := ⟨f.app, f.fixed, f.square⟩
  invFun b := ⟨b.val, b.property.1, b.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Theorem 11.9. All reidentifications correspond, including
distinct parallel reidentifications between the same endpoints. -/
def arrows (A B' : Repair H L S) : (A ⟶ B') ≃ (objects D S A ⟶ objects D S B') :=
  (labels A B').trans (((vertices C).subtypeEquiv
    (fun b => and_congr (fixed D b) (squares D S A B' b))).trans
    (labels (objects D S A) (objects D S B')).symm)

/-- The image comparison has exactly the conjugated component at
the renamed vertex, even at automorphisms of a single repair. -/
theorem app {A B' : Repair H L S} (f : A ⟶ B') (x : V) :
    (arrows D S A B' f).app (C.names.vertex x) = Conjugate.vertical p (C.j x) (f.app x) :=
  vertices_apply C f.app x

/-- Theorem 11.9. Conjugation is functorial on actual repairs. -/
def forward : Repair H L S ⥤ Repair H' M (scope D S) where
  obj := objects D S
  map {A B'} := arrows D S A B'
  map_id A := by
    apply Reident.ext
    intro y
    obtain ⟨x, rfl⟩ := C.names.vertex.surjective y
    rw [app, Reident.id_app, Reident.id_app, map_one]
  map_comp f g := by
    apply Reident.ext
    intro y
    obtain ⟨x, rfl⟩ := C.names.vertex.surjective y
    rw [app, Reident.comp_app, Reident.comp_app, app, app, map_mul]

end SHIGURE.Ariadne.Relabel
