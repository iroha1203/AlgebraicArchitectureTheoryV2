import Formal.SHIGURE.Part4.Ariadne.ShapeRead
import Formal.SHIGURE.Part4.Ariadne.ShapeUnique

/-! # Recovery of all diagrams from generators in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne.Shape
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {K : Cells.{u,v,s,r} V} {x y z : V}

namespace Diagram
variable {X : V → E} (A : Diagram K X)

/-- Evaluation on the original vertex is the specified object. -/
theorem extend_vertex (x : V) : A.extend.obj (vertex K x) = X x := rfl

/-- On the quotient, the functor still evaluates every generator as specified. -/
theorem extend_letter (e : Letter K x y) :
    A.extend.map ((project K).map (letter K e)) = A.value e := A.free_letter e

/-- Evaluation on the original edge is the actual operation. -/
theorem extend_edge (e : Edge V) : A.extend.map (edge K e) = A.op e :=
  A.extend_letter (.edge e.2.2)

/-- Evaluation on a comparison retains the specified isomorphism. -/
theorem extend_comparison (f : K.F) :
    A.extend.mapIso (comparison K f) = A.cmp f :=
  Iso.ext (A.extend_letter (.forward f))

/-- Equality of actual edges and comparisons suffices for equality of diagrams. -/
theorem ext {A B : Diagram K X} (h : A.op = B.op) (k : A.cmp = B.cmp) : A = B := by
  cases A
  cases B
  cases h
  cases k
  rfl

/-- The original data is recovered exactly. -/
theorem read_extend : read A.extend = A :=
  Diagram.ext (funext A.extend_edge) (funext A.extend_comparison)

end Diagram

/-- The given functor is recovered on all arrows, including composites and inverses. -/
theorem extend_read (F : J K ⥤ E) : (read F).extend = F := by
  refine functor_ext rfl ?_
  intro x y e
  rw [Diagram.extend_letter, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  cases e <;> rfl

/-- The presentation works for arbitrary object assignments. -/
def diagramEquiv (K : Cells V) (E : Type w) [Category.{t} E] :
    (Σ X : V → E, Diagram K X) ≃ (J K ⥤ E) where
  toFun A := A.2.extend
  invFun F := ⟨fun x => F.obj (vertex K x), read F⟩
  left_inv := fun ⟨X, A⟩ => congrArg (Sigma.mk X) A.read_extend
  right_inv := extend_read

end SHIGURE.Ariadne.Shape
