import Formal.SHIGURE.Part7.LocalReconstruction.RelativeReconstruction
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeStrictification
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Example
import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamilyExamples

/-! # Nontrivial fixed and moving identifications in Theorem 22.5

Use the actual two-point input symmetry of Construction 20.5. In one
case the mark controls the evaluation, in the other the parameter moves
and has a different local name. The last test uses the nonskeletal
singleton example of Chapter 8.

## Implementation notes

Two different actions of the same two-point symmetry distinguish transporting the mark
from transporting the parameter in Construction 20.5. A discrete input groupoid would
have no such comparison and could not detect either error.
-/

noncomputable section

universe b h v u w m

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits ConstrainedChanges SemanticChanges SolutionFamily

namespace Examples

open SolutionFamily.TwoPoint

/-- Retain the original primitive labels, while using the local graphs
for evaluation and for membership. -/
def same {U : Type b} [Category.{h} U] (R : Records.{b,h,v,u,w,m} U) :
    Presentation.{b,h,v,u,w,m,u,v,w,m} R where
  records a := R.changes.obj ⟨a⟩
  models a := R.models.obj ⟨a⟩
  record _ := CategoryTheory.Equivalence.refl
  model _ := CategoryTheory.Equivalence.refl

/-- Both marked records are admitted. Their unmarked data agree, but
the two values differ, so there is no comparison over the identity. -/
theorem marks_matter :
    let P := same (fixed endpoint input)
    let x := (P.total (evaluated ⊤)).obj initial
    let y := (P.total (evaluated ⊤)).obj (push initial swap)
    x.fiber.fst.fst = y.fiber.fst.fst ∧ x.fiber.snd.as.val = false ∧
      y.fiber.snd.as.val = true ∧ IsEmpty (x.fiber ⟶ y.fiber) := by
  refine ⟨rfl,rfl,rfl,⟨fun f => ?_⟩⟩
  exact Bool.false_ne_true (congrArg Subtype.val (Discrete.eq_of_hom f.snd))

/-- With the same records and primitive evaluation, the empty membership
table leaves no solutions. -/
theorem empty_allowed :
    IsEmpty ((same (fixed endpoint input)).Fiber (evaluated ⊥) point) :=
  ⟨fun x => x.snd.as.property⟩

/-- The two names are deliberately exchanged, independently of the
action of the input symmetry. -/
def named : Presentation labelled where
  records _ := Cat.of (Discrete Bool)
  models a := labelled.models.obj ⟨a⟩
  record _ := Discrete.equivalence
    (⟨Bool.not,Bool.not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)
  model _ := CategoryTheory.Equivalence.refl

/-- In the moving-rule example the parameter name changes in the opposite
direction to the evaluation value. -/
theorem renamed_parameter :
    let x := (named.total labelEvaluation).obj labelledInitial
    let y := push x swap
    x.fiber.fst.fst.as = true ∧ x.fiber.snd.as.val = false ∧
      y.fiber.fst.fst.as = false ∧ y.fiber.snd.as.val = true :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The nontrivial input comparison lifts in the original system and also
in the table system. Its base remains the exchange. -/
theorem moving_map :
    ((named.total labelEvaluation).map (pushHom labelledInitial swap)).base = swap := rfl

open ConstrainedChanges.Examples

/-- The chosen endpoint of the nonskeletal example has an isomorphic representative with a
different name. -/
private abbrev a : ModelGroupoid SingletonSetCategory := ⟨singletonSetObject true⟩

/-- The expanded fiber of Construction 8.8 retains the original witness while exposing the
isomorphic arrow. -/
private abbrev expanded :=
  CategoricalPullback.π₂ oldSingletonRecord (𝟭 _) ⋙ source SingletonSetCategory

/-- The original record cannot have the requested endpoint literally.
Reading its expansion and applying the replacement creates a strict
representative while retaining the original record. -/
theorem expansion_needed :
    IsEmpty (StrictEndpointFiber (oldSingletonRecord ⋙ source SingletonSetCategory) a) ∧
      Nonempty (StrictEndpointFiber expanded a) := by
  obtain ⟨⟨x⟩,empty⟩ := original_records_need_not_strictify
  let t := (expandEndpointFiber oldSingletonRecord .source a).obj x
  let e : 𝟭 _ ⋙ oldSingletonRecord ≅ oldSingletonRecord ⋙ mapChanges (𝟭 SingletonSetCategory) :=
    isoWhiskerLeft oldSingletonRecord (mapChangesId SingletonSetCategory).symm
  let y := (Expanded.fixed (𝟭 _) (𝟭 _) e .source a).obj t
  exact ⟨empty,⟨strictifyExpandedObj oldSingletonRecord .source a y⟩⟩

end Examples

end SHIGURE.Reconstruction.Relative
