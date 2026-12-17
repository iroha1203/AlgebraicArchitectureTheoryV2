import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberInsert

/-! # The public fiber and its kernel coordinate in Theorem 11.11 -/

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

/-- Remove the final public coordinate of a point known to lie
over p. The first public component and kernel coordinate are untouched. -/
def dropAt (a : Point (generate S M)) (h : a.1.val.2 = p) :
    Point (atValue S M p) :=
  (⟨a.1.val.1, (relation_iff S M p _).mp (h ▸ a.1.property)⟩, a.2)

/-- Evaluate the inserted point. -/
theorem drop_insert (a : Point (atValue S M p)) :
    dropAt S M p (insert S M p a) rfl = a := rfl

/-- No point of the generated fiber is lost. -/
theorem insert_drop (a : Point (generate S M)) (h : a.1.val.2 = p) :
    insert S M p (dropAt S M p a h) = a :=
  Prod.ext (Subtype.ext (Prod.ext rfl h.symm)) rfl

/-- Insertion reflects equality of points, including private data. -/
theorem insert_injective : Function.Injective (insert S M p) := by
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg (fun y => y.1.val.1) h))
    (congrArg (fun y : Point (generate S M) => y.2) h)

/-- The public fiber with private coordinates is exactly the
coordinate space at p, without choosing a point of that space. -/
def points : Point (atValue S M p) ≃ {a : Point (generate S M) // a.1.val.2 = p} where
  toFun a := ⟨insert S M p a, rfl⟩
  invFun a := dropAt S M p a.val a.property
  left_inv a := drop_insert S M p a
  right_inv a := Subtype.ext (insert_drop S M p a.val a.property)

end SHIGURE.Ariadne.Symbolic
