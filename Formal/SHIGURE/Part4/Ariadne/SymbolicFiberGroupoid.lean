import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberMove
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # The full groupoid over one parameter in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber
universe o u v w t i
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t} {P : Type i}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
  [AddCommGroup P] [Module k P]
  (S : System k X Z V B) (M : P →ₗ[k] V) (s : Blocks.Section S.D) (p : P)

open CategoryTheory

/-- The last coordinate of a generated object. -/
def over : ObjectProperty (Object (generate S M) s) :=
  fun a => a.point.1.val.2 = p

/-- All the symbolic points and comparisons above the given parameter. -/
abbrev Layer := (over S M s p).FullSubcategory

/-- The full subcategory at p retains inverses. -/
instance layerGroupoid : Groupoid (Layer S M s p) :=
  Groupoid.ofFullyFaithfulToGroupoid (ObjectProperty.ι (over S M s p))
    (ObjectProperty.fullyFaithfulι (over S M s p))

/-- Theorem 11.11. Only the parameter is added on objects.
Every vertex label, including every automorphism, is unchanged. -/
def record : Object (atValue S M p) s ⥤ Layer S M s p where
  obj a := ⟨⟨insert S M p a.point⟩, rfl⟩
  map {a b} f := ObjectProperty.homMk
    ⟨label f, (move_iff S M s p a.point b.point (label f)).mpr (target f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inverse on objects removes exactly the final coordinate. -/
def evaluate : Layer S M s p ⥤ Object (atValue S M p) s where
  obj a := ⟨dropAt S M p a.obj.point a.property⟩
  map {a b} f := by
    refine ⟨label f.hom, (move_iff S M s p _ _ (label f.hom)).mp ?_⟩
    change insert S M p (dropAt S M p b.obj.point b.property) =
      move (generate S M) s (insert S M p (dropAt S M p a.obj.point a.property)) _
    rw [insert_drop, insert_drop]
    exact target f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The original vertex correction is recovered on each arrow. -/
theorem evaluate_label {a b : Layer S M s p} (f : a ⟶ b) :
    label ((evaluate S M s p).map f) = label f.hom := rfl

/-- Recording a reidentification leaves its label intact. -/
theorem record_label {a b : Object (atValue S M p) s} (f : a ⟶ b) :
    label ((record S M s p).map f).hom = label f := rfl

end SHIGURE.Ariadne.Symbolic
