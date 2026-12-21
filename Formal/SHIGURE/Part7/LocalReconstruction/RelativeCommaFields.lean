import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFields
import Mathlib.CategoryTheory.Comma.Basic

/-! # Endpoints and state maps before admission (Setting 22.4)

## Implementation notes

Definition 8.1 allows the two raw structures and the state to fail separate
tests. Pair the two endpoint tables, then use their recovered carriers to
type the state queries. Reading a morphism of models here would already
require preservation. Comparisons in the comma category have two independent
blocks of map queries and one commutation equation. Taking `Fields.core`
afterwards tests both directions without imposing invertibility on the state.
-/

noncomputable section

universe k l d hk hl hd x y

namespace SHIGURE.Reconstruction.Relative.Fields

open CategoryTheory Geometry

variable {K : Type k} {L : Type l} {D : Type d}
  [Category.{hk} K] [Category.{hl} L] [Category.{hd} D]
  (A : Fields.{k,hk,x} K) (B : Fields.{l,hl,y} L)
  (carrier : ∀ a b : D, Rows.{hd,hd} (a ⟶ b)) (U : K ⥤ D) (V : L ⥤ D)

/-- Setting 22.4 for the raw base of Definition 8.1. The endpoint and
carrier formats supply the primitive entries for each directed map. -/
def comma : Fields.{max k l hd,max hk hl,max x y} (Comma U V) where
  objects := ((A.objects.pair B.objects).next
    (V := fun ab => U.obj ab.1 ⟶ V.obj ab.2)
    (fun ab => carrier (U.obj ab.1) (V.obj ab.2))).pack
    { toFun := fun t => ⟨t.1.1, t.1.2, t.2⟩
      invFun := fun c => ⟨(c.left, c.right), c.hom⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  arrows c e := (((A.arrows c.left e.left).pair (B.arrows c.right e.right)).check
    (fun f => U.map f.1 ≫ e.hom = c.hom ≫ V.map f.2)).pack
    { toFun := fun t => ⟨t.val.1, t.val.2, t.property⟩
      invFun := fun f => ⟨(f.left, f.right), f.w⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Assembly for `comma` uses the two local endpoints to interpret the
state entries, before the preservation or Law tests of Definition 8.1. -/
theorem comma_object (t : (comma A B carrier U V).objects.Data) :
    (comma A B carrier U V).objects.assemble t =
      ⟨A.objects.assemble t.1.1, B.objects.assemble t.1.2, (carrier _ _).assemble t.2⟩ :=
  rfl

/-- The two projections of a recovered square use exactly the supplied
endpoint rows, including for noninvertible maps in Theorem 22.5. -/
theorem comma_components (c e : Comma U V) (t : ((comma A B carrier U V).arrows c e).Data) :
    (((comma A B carrier U V).arrows c e).assemble t).left =
      (A.arrows c.left e.left).assemble t.val.1 ∧
    (((comma A B carrier U V).arrows c e).assemble t).right =
      (B.arrows c.right e.right).assemble t.val.2 :=
  ⟨rfl, rfl⟩

/-- Theorem 22.5, directed comparison test. Two independently given map
tables occur together precisely when the state square commutes. -/
theorem comma_square_iff (c e : Comma U V)
    (f : (A.arrows c.left e.left).Data) (g : (B.arrows c.right e.right).Data) :
    (∃ t : ((comma A B carrier U V).arrows c e).Data, t.val = (f, g)) ↔
      U.map ((A.arrows c.left e.left).assemble f) ≫ e.hom =
        c.hom ≫ V.map ((B.arrows c.right e.right).assemble g) := by
  constructor
  · rintro ⟨⟨p, h⟩, rfl⟩
    exact h
  · exact fun h => ⟨⟨(f, g), h⟩, rfl⟩

end SHIGURE.Reconstruction.Relative.Fields
