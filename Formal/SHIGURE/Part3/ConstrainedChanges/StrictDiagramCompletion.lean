import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionBase
import Mathlib.CategoryTheory.Types.Basic

/-! # Strict fixed-diagram completions

## Implementation notes

The strict groupoid is the full subcategory of the existing completion
 groupoid for which restriction and its specified identification are literal.
Comparisons then already satisfy Equation (8.2); no full-subcategory hypothesis
on the inclusion of the fixed shape is imposed.
-/

universe u v u₁ v₁ u₂ v₂
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits
variable {J : Type u} [Category.{v} J] {K : Type u₁} [Category.{v₁} K]
  {A : Type u₂} [Category.{v₂} A]

/-- The literal fixed diagram and its identity identification in Theorem 8.12. -/
def IsStrictDiagramCompletion (ι : K ⥤ J) (fixed : K ⥤ A)
     : ObjectProperty (DiagramCompletion ι fixed) :=
  fun D => ∃ h : ι ⋙ D.fst.of = fixed, fixedIdentification ι fixed D = eqToIso h

/-- Strict fixed completions retain all comparison arrows satisfying Equation (8.2). -/
abbrev StrictDiagramCompletion (ι : K ⥤ J) (fixed : K ⥤ A) :=
  (IsStrictDiagramCompletion ι fixed).FullSubcategory

/-- A diagram whose restriction is literally fixed has a canonical strict completion. -/
def strictDiagramCompletionObj (ι : K ⥤ J) (fixed : K ⥤ A)
    (D : J ⥤ A) (h : ι ⋙ D = fixed) : StrictDiagramCompletion ι fixed :=
  ⟨diagramCompletionObj ι fixed D (eqToIso h), ⟨h, rfl⟩⟩

/-- Fixed Bool data for the positive and negative strictness examples of Theorem 8.12. -/
private abbrev boolFixedDiagram : Discrete PUnit ⥤ Type :=
  (Functor.const (Discrete PUnit)).obj Bool

/-- The nonidentity fixed identification used to test strictness in Theorem 8.12. -/
private def boolTwist : boolFixedDiagram ≅ boolFixedDiagram :=
  NatIso.ofComponents (fun _ => Equiv.toIso ({ toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not, right_inv := Bool.not_not } : Bool ≃ Bool)) (by intro i j f; simp)

/-- A genuine set-valued completion with the identity fixed identification is strict. -/
theorem bool_identity_completion_strict :
    IsStrictDiagramCompletion (𝟭 (Discrete PUnit)) boolFixedDiagram
      (diagramCompletionObj _ _ boolFixedDiagram (Functor.leftUnitor _)) := by
  exact ⟨rfl, rfl⟩

/-- A nonidentity fixed identification is real completion data and is not strict. -/
theorem bool_twisted_completion_not_strict :
    ¬ IsStrictDiagramCompletion (𝟭 (Discrete PUnit)) boolFixedDiagram
      (diagramCompletionObj _ _ boolFixedDiagram
        (Functor.leftUnitor _ ≪≫ boolTwist)) := by
  rintro ⟨h, e⟩
  cases h
  have q := congrArg (fun z => z.hom.app (Discrete.mk PUnit.unit) false) e
  change true = false at q
  cases q

end SHIGURE.ConstrainedChanges
