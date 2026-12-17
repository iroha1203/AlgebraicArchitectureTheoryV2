import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverCompare

/-! # Public values and private coordinates in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber CategoryTheory
universe o u v w t i
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t} {P : Type i}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
  [AddCommGroup P] [Module k P]
  (S : System k X Z V B) (M : P →ₗ[k] V) (s : Blocks.Section S.D) (p : P)
  {T : System k X Z V B} (h : atValue S M p = T)

/-- The public edge assignment is the first component of the generated one. -/
theorem public_to (a : Layer S M s p) :
    ((toActual S M s p h).obj a).point.1.val = a.obj.point.1.val.1 := by
  subst T
  rfl

/-- The reverse comparison retains the public assignment. -/
theorem public_from (a : Object T (sectionAt S M s p h)) :
    ((fromActual S M s p h).obj a).obj.point.1.val.1 = a.point.1.val := by
  subst T
  rfl

/-- The kernel entry itself survives evaluation. -/
theorem private_to (a : Layer S M s p) :
    ((toActual S M s p h).obj a).point.2.val = a.obj.point.2.val := by
  subst T
  rfl

/-- Reconstructing the private corrections commutes with evaluation. -/
theorem recover_to (a : Layer S M s p) :
    (recov T (sectionAt S M s p h) ((toActual S M s p h).obj a).point).val.1 =
      (recov (generate S M) s a.obj.point).val.1 := by
  subst T
  have e := recover_insert S M s p (dropAt S M p a.obj.point a.property)
  rw [insert_drop] at e
  exact congrArg (fun q => q.val.1) e.symm

/-- Vertex labels pass unchanged in both directions, even for stabilizers. -/
theorem label_to {a b : Layer S M s p} (f : a ⟶ b) :
    label ((toActual S M s p h).map f) = label f.hom := by
  subst T
  rfl

/-- Record the same vertex correction over the parameter. -/
theorem label_from {a b : Object T (sectionAt S M s p h)} (f : a ⟶ b) :
    label ((fromActual S M s p h).map f).hom = label f := by
  subst T
  rfl

end SHIGURE.Ariadne.Symbolic
