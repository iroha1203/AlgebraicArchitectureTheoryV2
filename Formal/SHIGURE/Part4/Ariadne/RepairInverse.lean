import Formal.SHIGURE.Part4.Ariadne.RepairEquivalence

/-! # The explicit inverse functor of Theorem 11.5

## Implementation notes

A choice of isomorphic preimages need not give the specified lifts
or vertex labels. Realize each arrow on the actual edges and prove
both functor equalities before bundling the equivalence. This keeps
the component formulas valid for arbitrary solution endpoints.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

/-- Apply the very same vertex labels to the realized endpoints. -/
def Translation.realize {A B : Solution H L S} (f : Translation A B) :
    Reident A.realize B.realize where
  app x := R.vertical (f.b.val x)
  fixed x hx := by
    have e : f.b.val x = 0 :=
      congrFun (show L.P.cut0 R f.b.val = 0 from f.b.property.1) ⟨x, hx⟩
    rw [e]
    rfl
  square := (R.square_iff A.h.val B.h.val f.b.val).mpr (congrArg Subtype.val f.target)

/-- Realization is functorial without choosing an isomorphic representative. -/
def realizeFunctor (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :
    Solution H L S ⥤ Repair H L S where
  obj := Solution.realize
  map := Translation.realize
  map_id _ := Reident.ext fun _ => rfl
  map_comp f g := by
    apply Reident.ext
    intro x
    change R.vertical ((f.b + g.b).val x) = R.vertical (g.b.val x) * R.vertical (f.b.val x)
    rw [add_comm]
    rfl

/-- Transport along equality does not change a vertex. -/
theorem Reident.eqToHom_app {A B : Repair H L S} (e : A = B) (x : V) :
    Reident.app (eqToHom e) x = 1 := by cases e; rfl

/-- Equality transport in solution coordinates has zero translation label. -/
theorem Translation.eqToHom_b {A B : Solution H L S} (e : A = B) :
    Translation.b (eqToHom e) = 0 := by cases e; rfl

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate)

/-- Both lifts and automorphism components are recovered on the nose. -/
theorem solve_realize_id : solveFunctor H L S ⋙ realizeFunctor H L S = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun A => A.realize_solve) ?_
  intro A B f
  apply Reident.ext
  intro x
  rw [Reident.comp_app, Reident.comp_app, Reident.eqToHom_app, Reident.eqToHom_app,
    one_mul, mul_one]
  rfl

/-- The edge and vertex coordinates are recovered on the nose. -/
theorem realize_solve_id : realizeFunctor H L S ⋙ solveFunctor H L S = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun A => A.solve_realize) ?_
  intro A B f
  apply Translation.ext
  rw [Translation.comp_b, Translation.comp_b, Translation.eqToHom_b, Translation.eqToHom_b,
    zero_add, add_zero]
  rfl

/-- The equivalence in Theorem 11.5 uses the specified mutually inverse functors. -/
def solutionEquivalence : Repair H L S ≌ Solution H L S :=
  CategoryTheory.Equivalence.mk (solveFunctor H L S) (realizeFunctor H L S)
    (eqToIso (solve_realize_id H L S).symm) (eqToIso (realize_solve_id H L S))

/-- Strict recovery of every repair and every reidentification. -/
theorem solutionEquivalence_forward_inverse :
    (solutionEquivalence H L S).functor ⋙ (solutionEquivalence H L S).inverse = 𝟭 _ :=
  solve_realize_id H L S

/-- Strict recovery of every solution and every translation. -/
theorem solutionEquivalence_inverse_forward :
    (solutionEquivalence H L S).inverse ⋙ (solutionEquivalence H L S).functor = 𝟭 _ :=
  realize_solve_id H L S

/-- The forward map retains every vertical component of a reidentification. -/
theorem solutionEquivalence_forward_app {A B : Repair H L S} (f : A ⟶ B) (x : V) :
    R.vertical (((solutionEquivalence H L S).functor.map f).b.val x) = f.app x := rfl

/-- Every inverse vertex component is exactly the given label. -/
theorem solutionEquivalence_inverse_app {A B : Solution H L S} (f : A ⟶ B) (x : V) :
    ((solutionEquivalence H L S).inverse.map f).app x = R.vertical (f.b.val x) := rfl

/-- The inverse chooses the prescribed lift on every edge. -/
theorem solutionEquivalence_inverse_lift (A : Solution H L S) (e : Edge V) :
    ((solutionEquivalence H L S).inverse.obj A).lift e = R.newLift A.h.val e := rfl

end SHIGURE.Ariadne
