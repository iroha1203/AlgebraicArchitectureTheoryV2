import Formal.SHIGURE.Part4.Ariadne.RenameData

/-! # Comparison of actual paths in Theorem 11.9

The edge squares compose in travel order. The same induction applies
to the original, reference and corrected operations.
-/

noncomputable section
namespace SHIGURE.Ariadne.Rename
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}

/-- Path API for the primitive comparison of Theorem 11.9. It suffices
to check the square on each named edge of the two operation families. -/
theorem path (C : Comparison H H') (A : Operations X) (B' : Operations Y)
    (h : ∀ a : Edge V, A a ≫ (C.j a.2.1).hom = (C.j a.1).hom ≫ B' (C.names.edges a))
    (l : Quiver.Path x y) :
    Operations.path A l ≫ (C.j y).hom =
      (C.j x).hom ≫ Operations.path B' (C.names.graph.mapPath l) := by
  induction l with
  | nil =>
    rw [Prefunctor.mapPath_nil, Operations.path_nil, Operations.path_nil,
      Category.id_comp, Category.comp_id]
  | @cons y z l e ih =>
    have he : A ⟨y, z, e⟩ ≫ (C.j z).hom =
        (C.j y).hom ≫ B' ⟨_, _, C.names.graph.map e⟩ := h ⟨y, z, e⟩
    rw [Prefunctor.mapPath_cons, Operations.path_cons, Operations.path_cons,
      Category.assoc, he, ← Category.assoc, ih, Category.assoc]

/-- The original edge squares in Theorem 11.9 compare the composites
before core reselection. -/
theorem original_path (C : Comparison H H') (l : Quiver.Path x y) :
    Operations.path R.original l ≫ (C.j y).hom =
      (C.j x).hom ≫ Operations.path T.original (C.names.graph.mapPath l) :=
  path C R.original T.original C.valid.original l

/-- The reference edge squares in Theorem 11.9 compare the paths
used in the face equations of Setting 11.1. -/
theorem base_path (C : Comparison H H') (l : Quiver.Path x y) :
    R.path l ≫ (C.j y).hom = (C.j x).hom ≫ T.path (C.names.graph.mapPath l) :=
  path C R.base T.base C.valid.base l

end SHIGURE.Ariadne.Rename
