import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberGroupoid

/-! # Strict inverse functors for evaluation in Theorem 11.11 -/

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

/-- Recording a parameter and reading it back gives the initial functor. -/
theorem record_evaluate :
    record S M s p ⋙ evaluate S M s p = 𝟭 _ := rfl

/-- The object identity on the whole fiber uses only the final
coordinate, independently of the choice of section. -/
theorem restore (a : Layer S M s p) :
    (record S M s p).obj ((evaluate S M s p).obj a) = a :=
  ObjectProperty.FullSubcategory.ext (Fiber.Object.ext (insert_drop S M p a.obj.point a.property))

/-- Transport in the full subcategory contributes no correction. -/
theorem change_label {a b : Layer S M s p} (h : a = b) :
    label (eqToHom h).hom = 0 := by
  cases h
  rfl

/-- Theorem 11.11. All reidentifications are recovered strictly after
passing through the system at the observed value. -/
theorem evaluate_record :
    evaluate S M s p ⋙ record S M s p = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (restore S M s p) ?_
  intro a b f
  apply ObjectProperty.hom_ext
  apply Fiber.hom_ext
  change label f.hom =
    label ((eqToHom (restore S M s p a)).hom ≫ f.hom ≫
      (eqToHom (restore S M s p b).symm).hom)
  rw [label_comp, label_comp, change_label, change_label, zero_add, add_zero]

end SHIGURE.Ariadne.Symbolic
