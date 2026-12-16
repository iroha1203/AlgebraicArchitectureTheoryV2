import Formal.SHIGURE.Part4.Ariadne.ShapeData

/-! # Diagrams given on generators in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne.Shape
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {K : Cells.{u,v,s,r} V} {x y z : V}

/-- The data for a diagram with a given family of objects, including
one actual isomorphism at the target of each face. -/
structure Diagram (K : Cells V) (X : V → E) where
  /-- The actual edges in the diagram. -/
  op : Operations X
  /-- The invertible comparison generators. -/
  cmp : ∀ f : K.F, X (K.tgt f) ≅ X (K.tgt f)
  /-- The face Law in travel order. -/
  law : ∀ f, Operations.path op (K.left f) ≫ (cmp f).hom = Operations.path op (K.right f)

namespace Diagram
variable {X : V → E} (A : Diagram K X)

/-- Evaluate a generator in its indicated orientation. -/
def value : {x y : V} → Letter K x y → (X x ⟶ X y)
  | _, _, .edge e => A.op ⟨_, _, e⟩
  | _, _, .forward f => (A.cmp f).hom
  | _, _, .backward f => (A.cmp f).inv

/-- Interpret the enlarged quiver. -/
def assign : Node K ⥤q E where
  obj x := X x
  map e := A.value e

/-- Evaluation of arbitrary words, before imposing relations. -/
def free : Paths (Node K) ⥤ E := Paths.lift A.assign

/-- Evaluation on a generator. -/
theorem free_letter (e : Letter K x y) : A.free.map (letter K e) = A.value e :=
  Paths.lift_toPath A.assign (X := x) (Y := y) e

/-- On words with only original edges, this evaluates the original path. -/
theorem free_path (b : Path x y) :
    A.free.map (Operations.path (edges K) b) = Operations.path A.op b := by
  induction b with
  | nil => exact A.free.map_id _
  | cons b e ih =>
    rw [Operations.path_cons, Operations.path_cons, A.free.map_comp, ih]
    exact congrArg (_ ≫ ·) (A.free_letter (.edge e))

/-- The two inverse relations and the face relations all hold. -/
theorem sound (x y : Paths (Node K)) (f g : x ⟶ y) (h : Rel K f g) :
    A.free.map f = A.free.map g := by
  cases h with
  | forward_backward f =>
    rw [A.free.map_comp, free_letter, free_letter, A.free.map_id]
    exact (A.cmp f).hom_inv_id
  | backward_forward f =>
    rw [A.free.map_comp, free_letter, free_letter, A.free.map_id]
    exact (A.cmp f).inv_hom_id
  | face f =>
    rw [A.free.map_comp, free_letter, free_path, free_path]
    exact A.law f

/-- The required functor on the presented category. -/
def extend : J K ⥤ E := CategoryTheory.Quotient.lift (Rel K) A.free A.sound

end Diagram
end SHIGURE.Ariadne.Shape
