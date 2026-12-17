import Formal.SHIGURE.Part4.Ariadne.StrictListArrows
import Formal.SHIGURE.Part4.Ariadne.GlobalListArrows
import Formal.SHIGURE.Part4.Ariadne.UnifyValues

/-! # Comparing the two enumerations of reidentifications in Theorem 11.7

## Implementation notes

Use the hom equivalence of (11.8) at the given repairs. Comparing only
the induced translations would lose distinct automorphisms. Restriction
along the coordinate functor retains the label at each vertex, including
vertices incident to no edge.
-/

noncomputable section
namespace SHIGURE.Ariadne.StrictList
open CategoryTheory Quiver Assembly Space
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {D : Type m} [Category.{n} D]
  {p : E ⥤ B₀} {q : B₀ ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l} {S : Set L.Candidate}
  (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))
  [DecidableEq k] [Fintype J] [DecidableEq J]
  [Fintype (SharedTest.Vertices C)] [Fintype (G0 k L.P R)]
  (rows : ∀ x, List (R.A x →ₗ[k] k))
  (xs : List (G1 k L.P R →ₗ[k] k))
  (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1), R.edgeRho d (r • a) = r • R.edgeRho d a)
  (A B : Repair H L S)
  [∀ i, Fintype (((Unify.coordinates C outside S).obj A).point i ⟶
    ((Unify.coordinates C outside S).obj B).point i)]
  (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b)
  (sx : ∀ x y : G1 k L.P R, (∀ f ∈ xs, f x = f y) → x = y)

/-- Theorem 11.7, step 5. Identify the direct enumeration for linear
transport with the matching families from (11.10) over the finite closed
cover. Finite bases over the finite field give the separating rows and
vertex lists, and the local arrow enumeration supplies the factors. -/
def comparison :
    ↥(GlobalList.labels xs lin A B) ≃ ↥(comparisons C rows
      ((Unify.coordinates C outside S).obj A) ((Unify.coordinates C outside S).obj B)) :=
  ((GlobalList.arrowEquiv xs lin A B sx).trans
    ((Unify.fullyFaithful C outside cover S).homEquiv (X := A) (Y := B))).trans
      (arrowEquiv C rows ((Unify.coordinates C outside S).obj A)
        ((Unify.coordinates C outside S).obj B) sep).symm

/-- Theorem 11.7, step 5. Projection API for `comparison`. Under the
same finite basis tests, every chart reads the original vertex label. -/
theorem comparison_label (b : ↥(GlobalList.labels xs lin A B)) (i : J)
    (x : (C i).U.vertices) :
    (Fiber.label ((comparison C outside cover rows xs lin A B sep sx b).val i)).val x =
      b.val.val x.val := rfl

/-- Theorem 11.7, step 5. Inverse projection API for `comparison`.
The closed cover and separating rows ensure that the recovered global
label agrees with every occurrence in the enumerated family. -/
theorem comparison_symm_label (f : ↥(comparisons C rows
    ((Unify.coordinates C outside S).obj A) ((Unify.coordinates C outside S).obj B)))
    (i : J) (x : (C i).U.vertices) :
    ((comparison C outside cover rows xs lin A B sep sx).symm f).val.val x.val =
      (Fiber.label (f.val i)).val x := by
  have h := comparison_label C outside cover rows xs lin A B sep sx
    ((comparison C outside cover rows xs lin A B sep sx).symm f) i x
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end SHIGURE.Ariadne.StrictList
