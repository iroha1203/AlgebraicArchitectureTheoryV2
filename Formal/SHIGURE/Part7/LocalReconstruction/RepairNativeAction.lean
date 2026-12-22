import Formal.SHIGURE.Part7.LocalReconstruction.RepairSelected

/-! # Reading the action groupoid of Equation (22.7) through both pullbacks

## Implementation notes

Theorem 11.5 identifies actual repairs with corrections. Its composite
with the native comparison is exactly evaluation at zero. The section
uses the chosen label and commutes with permission inclusions in the
same direction as physical realization. The forward maps are available
before choosing that label.
-/

noncomputable section

universe u v w t i j m n s r l o d

namespace SHIGURE.Reconstruction.RepairRule.Native

open CategoryTheory Quiver Ariadne

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}
  {L : Layout K} {S T U : Set L.Candidate} {I : Type l} {J : I → Type o} {W : Type d}

open ActionRule ActionData
attribute [local instance] ActionRule.output

variable (H L S) (c : W ≃ (∀ i, J i))

/-- Evaluate the edge and vertex graphs at zero in the local fibers. -/
def atZero : Local H L S c ⥤ Solution H L S :=
  project H L S c ⋙ Table.toSolution H L S J

/-- Every coordinate of the action object is visible at the origin. -/
theorem edge_zero (A : Local H L S c) (e : Edge V) :
    ((atZero H L S c).obj A).h.val e = A.fst.fst.ops.apply e 0 := rfl

/-- Every vertex component of a comparison is its translation at zero. -/
theorem vertex_zero {A B : Local H L S c} (f : A ⟶ B) (x : V) :
    ((atZero H L S c).map f).b.val x = f.fst.fst.graph.apply x 0 := rfl

/-- The change family has the prescribed comparison to the action groupoid. -/
theorem atZero_square :
    (solutions H L S c).functor ⋙ atZero H L S c =
      forgetWitnesses H L S W ⋙ ActionRule.solve H L S W := by
  change (solutions H L S c).functor ⋙ project H L S c ⋙ Table.toSolution H L S J = _
  rw [← Functor.assoc, project_solutions, ← Table.toFamily_solution c H L S,
    ← Functor.assoc, Table.fromFamily_toFamily, Functor.id_comp]

/-- Compose with the actual equivalence of Theorem 11.5. -/
def action (w : W) : Local H L S c ≌ Solution H L S :=
  (physicalEquivalence H L S c w).trans (solutionEquivalence H L S)

/-- Reading the actual lift is the fixed realization of the correction. -/
theorem zero_realize :
    atZero H L S c ⋙ realizeFunctor H L S = physical H L S c :=
  Functor.assoc (project H L S c) (Table.toSolution H L S J) (realizeFunctor H L S)

/-- The entire composite in Theorem 22.5, including the comparison
between any pair of different labels, is the zero evaluation. -/
theorem action_functor (w : W) : (action H L S c w).functor = atZero H L S c := by
  change physical H L S c ⋙ solveFunctor H L S = _
  rw [← zero_realize, Functor.assoc, realize_solve_id, Functor.comp_id]

/-- Compose strict sections without reducing the underlying categories of models. -/
private theorem sections_comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (F : A ≌ B) (G : B ≌ C) (h : F.inverse ⋙ F.functor = 𝟭 _)
    (k : G.inverse ⋙ G.functor = 𝟭 _) :
    (F.trans G).inverse ⋙ (F.trans G).functor = 𝟭 _ := by
  change (G.inverse ⋙ F.inverse) ⋙ (F.functor ⋙ G.functor) = 𝟭 _
  rw [Functor.assoc, ← Functor.assoc F.inverse, h, Functor.id_comp, k]

/-- The inverse reads back to the original action on objects and arrows. -/
theorem action_section (w : W) :
    (action H L S c w).inverse ⋙ atZero H L S c = 𝟭 _ := by
  rw [← action_functor H L S c w]
  exact sections_comp (physicalEquivalence H L S c w) (solutionEquivalence H L S)
    (physical_section H L S c w) (solutionEquivalence_inverse_forward H L S)

/-- The inverse uses precisely the prescribed origin record. -/
theorem action_label (w : W) (a : Solution H L S) :
    physicalObjects H L S c ((action H L S c w).inverse.obj a) =
      ((realizeFunctor H L S).obj a, c w) :=
  physical_inverse H L S c w ((realizeFunctor H L S).obj a)

variable {L S}

/-- Inclusion on the local pullbacks retains the entire action comparison. -/
theorem enlarge_atZero (i : S ⊆ T) :
    enlarge H c i ⋙ atZero H L T c = atZero H L S c ⋙ solutionInclusion L H i := by
  change (enlarge H c i ⋙ project H L T c) ⋙ Table.toSolution H L T J = _
  rw [enlarge_project, Functor.assoc, Table.enlarge_toSolution]
  rfl

/-- Realizing the solution at a fixed label commutes with the same inclusion. -/
theorem enlarge_action_inverse (w : W) (i : S ⊆ T) :
    (action H L S c w).inverse ⋙ enlarge H c i =
      solutionInclusion L H i ⋙ (action H L T c w).inverse := by
  change ((solutionEquivalence H L S).inverse ⋙ (physicalEquivalence H L S c w).inverse) ⋙
    enlarge H c i = _ ⋙ ((solutionEquivalence H L T).inverse ⋙ (physicalEquivalence H L T c w).inverse)
  rw [Functor.assoc, enlarge_inverse, ← Functor.assoc, ← inverse_natural, Functor.assoc]

end SHIGURE.Reconstruction.RepairRule.Native
