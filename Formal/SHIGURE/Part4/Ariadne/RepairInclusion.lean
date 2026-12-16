import Formal.SHIGURE.Part4.Ariadne.RepairInverse

/-! # Enlargement of the permission set in Theorem 11.5

## Implementation notes

Both inclusions keep all coordinates. At an edge which is still
forbidden, use its previous equality to the reference operation.
The two composites of functors then agree on the nose.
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

variable (L H)

/-- The inclusion of actual repairs keeps every operation, lift and component. -/
def repairInclusion (i : S ⊆ T) : Repair H L S ⥤ Repair H L T where
  obj A := {
    lift := A.lift
    op := A.op
    over := A.over
    factor := A.factor
    face := A.face
    fixed := A.fixed
    forbidden := fun e he => A.forbidden e (fun a => he (i a))
  }
  map f := { app := f.app, fixed := f.fixed, square := f.square }
  map_id _ := Reident.ext fun _ => rfl
  map_comp _ _ := Reident.ext fun _ => rfl

/-- The inclusion on the solution side uses the two subgroup inclusions. -/
def solutionInclusion (i : S ⊆ T) : Solution H L S ⥤ Solution H L T where
  obj A := ⟨L.inc1 R i A.h, A.equation⟩
  map f := {
    b := L.inc0 R i f.b
    target := by
      have e := congrArg Subtype.val f.target
      exact Subtype.ext e
  }
  map_id _ := Translation.ext (Subtype.ext rfl)
  map_comp _ _ := Translation.ext (Subtype.ext rfl)

/-- The coordinate equivalence commutes with enlargement on objects and morphisms. -/
theorem solve_natural (i : S ⊆ T) :
    repairInclusion L H i ⋙ solveFunctor H L T =
      solveFunctor H L S ⋙ solutionInclusion L H i := rfl

/-- Realization also preserves the operations when changing scope. -/
theorem realize_natural (i : S ⊆ T) (A : Solution H L S) :
    ((solutionInclusion L H i).obj A).realize =
      (repairInclusion L H i).obj A.realize := rfl

/-- Each translation remains the same family of actual vertex automorphisms. -/
theorem reident_natural (i : S ⊆ T) {A B : Repair H L S} (a : A.solve ⟶ B.solve) :
    (repairInclusion L H i).map (Reident.ofTranslation a) =
      (reidentEquiv ((repairInclusion L H i).obj A) ((repairInclusion L H i).obj B)).symm
        ((solutionInclusion L H i).map a) := rfl

/-- Keeping the permissions unchanged preserves actual repairs identically. -/
theorem repairInclusion_id :
    repairInclusion L H (Set.Subset.refl S) = 𝟭 _ := rfl

/-- The identity inclusion preserves both labels of the equation groupoid. -/
theorem solutionInclusion_id :
    solutionInclusion L H (Set.Subset.refl S) = 𝟭 _ := rfl

/-- Two successive permission increases give the same functor on repairs. -/
theorem repairInclusion_comp {U : Set L.Candidate} (i : S ⊆ T) (j : T ⊆ U) :
    repairInclusion L H i ⋙ repairInclusion L H j = repairInclusion L H (i.trans j) := rfl

/-- Two successive permission increases give the same functor on solutions. -/
theorem solutionInclusion_comp {U : Set L.Candidate} (i : S ⊆ T) (j : T ⊆ U) :
    solutionInclusion L H i ⋙ solutionInclusion L H j = solutionInclusion L H (i.trans j) := rfl

/-- The inverse functor commutes strictly with permission enlargement
on every solution and every vertex label. -/
theorem inverse_natural (i : S ⊆ T) :
    solutionInclusion L H i ⋙ (solutionEquivalence H L T).inverse =
      (solutionEquivalence H L S).inverse ⋙ repairInclusion L H i := rfl

end SHIGURE.Ariadne
