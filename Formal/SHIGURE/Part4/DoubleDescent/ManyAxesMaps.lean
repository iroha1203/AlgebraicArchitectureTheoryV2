import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesData

/-! # Local maps in the family of mixed squares of Theorem 10.6

## Implementation notes

Definition 10.4 uses one family of local maps throughout. A product of
hom sets for the individual faces would allow unrelated local maps and
would lose the horizontal equation when the remaining index is empty.
We keep a single map in C and evaluate only the vertical equation in
the product category. Each projection uses the original exchange
isomorphisms of its face via `mixed_iff`.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory
universe w u v a b c d e f g h l m
namespace Face
variable {C : Type u} [Category.{v} C] {D : Type a} [Category.{b} D]
  {p q : C ⥤ D} {I : Type w} {E : I → Type c} [∀ i, Category.{d} (E i)]
  {H : I → Type e} [∀ i, Category.{f} (H i)] {r s : ∀ i, C ⥤ E i}
  (B : ∀ i, Face p q (r i) (s i) (H i))

/-- All local maps of Definition 10.4, with the remaining squares tested
separately as in the induction of Theorem 10.6. -/
def homEquiv (X Y : (combine B).Double) :
    (X ⟶ Y) ≃ { k : X.obj ⟶ Y.obj //
      p.map k ≫ Y.θ.hom = X.θ.hom ≫ q.map k ∧
      ∀ i, (r i).map k ≫ (Pi.isoApp Y.η i).hom = (Pi.isoApp X.η i).hom ≫ (s i).map k } where
  toFun k := ⟨k.app, k.hor, fun i => congrFun k.ver i⟩
  invFun k := ⟨k.val, k.property.1, funext k.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reading a compatible map gives its original local family. -/
theorem homEquiv_apply_val {X Y : (combine B).Double} (k : X ⟶ Y) :
    (homEquiv B X Y k).val = k.app := rfl

/-- Assembling the individual equations leaves the local map unchanged. -/
theorem homEquiv_symm_apply_app {X Y : (combine B).Double} (k : X.obj ⟶ Y.obj)
    (hor : p.map k ≫ Y.θ.hom = X.θ.hom ≫ q.map k)
    (ver : ∀ i, (r i).map k ≫ (Pi.isoApp Y.η i).hom = (Pi.isoApp X.η i).hom ≫ (s i).map k) :
    ((homEquiv B X Y).symm ⟨k, hor, ver⟩).app = k := rfl

/-- Retain the chosen direction and direction `i` with their mixed
square (10.1) and every compatible local map. -/
def project (i : I) : (combine B).Double ⥤ (B i).grid.Double where
  obj X := ⟨X.obj, X.θ, Pi.isoApp X.η i, (mixed_iff B (X := X.obj) X.θ X.η).mp X.mixed i⟩
  map k := ⟨k.app, k.hor, congrFun k.ver i⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every face carries the same horizontal transition and maps. -/
theorem project_horizontal (i : I) :
    project B i ⋙ (B i).grid.horizontal = (combine B).horizontal := rfl

/-- The second transition on a face is the specified component of the family. -/
theorem project_obj_η (i : I) (X : (combine B).Double) :
    ((project B i).obj X).η = Pi.isoApp X.η i := rfl

/-- Projection to a single mixed square retains the entire local map. -/
theorem project_map_app (i : I) {X Y : (combine B).Double} (k : X ⟶ Y) :
    ((project B i).map k).app = k.app := rfl

/-- Equality of local maps can be checked on any one of the mixed faces. -/
theorem project_faithful (i : I) : (project B i).Faithful where
  map_injective {X Y} _ _ h :=
    Grid.map_ext (congrArg (fun k : (project B i).obj X ⟶ (project B i).obj Y => k.app) h)

end Face
end SHIGURE.Transition
