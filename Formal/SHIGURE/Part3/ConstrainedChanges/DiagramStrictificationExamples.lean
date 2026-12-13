import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramStrictification
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.CodiscreteCategory

/-! # Nonfull inclusions and colliding fixed objects

The first example retains a genuinely noninvertible set map along an ambient
arrow absent from the fixed discrete shape. The second uses the actual mathlib
codiscrete category: distinct, isomorphic fixed objects cannot both become the
literal value of a single ambient object.

## Implementation notes

The parallel-pair category exposes ambient arrows absent from the fixed
discrete shape. `Codiscrete Bool` supplies distinct isomorphic objects for
the collision counterexample without identifying their object names.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramStrictificationExamples
open CategoryTheory CategoryTheory.Limits

/-- Keep both objects of the parallel-pair shape, but none of its ordinary edges. -/
def nonfullInclusion : Discrete WalkingParallelPair ⥤ WalkingParallelPair :=
  Discrete.functor id

/-- The inclusion is injective on the complete ambient object set. -/
theorem nonfullInclusion_object_injective : Function.Injective nonfullInclusion.obj := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact congrArg Discrete.mk h

/-- The left parallel edge has no preimage in the fixed shape. -/
theorem nonfullInclusion_not_full : ¬ nonfullInclusion.Full := by
  intro h
  letI := h
  have f : Discrete.mk WalkingParallelPair.zero ⟶ Discrete.mk WalkingParallelPair.one :=
    nonfullInclusion.preimage WalkingParallelPairHom.left
  have q := Discrete.eq_of_hom f
  cases q

/-- A set-valued diagram whose left edge collapses both Boolean values. -/
def ordinaryDiagram : WalkingParallelPair ⥤ Type :=
  parallelPair (fun _ : Bool => false) (fun b : Bool => b)

/-- The ambient left edge is genuinely noninvertible after realization in sets. -/
theorem ordinaryDiagram_left_not_isIso :
    ¬ IsIso (ordinaryDiagram.map WalkingParallelPairHom.left) := by
  intro h
  have hi := (isIso_iff_bijective (ordinaryDiagram.map WalkingParallelPairHom.left)).mp h
  have q : false = true := hi.1 (show ordinaryDiagram.map WalkingParallelPairHom.left false =
      ordinaryDiagram.map WalkingParallelPairHom.left true from rfl)
  cases q

/-- Independent completion data for the actual diagram with its fixed restriction. -/
def nonfullCompletion : DiagramCompletion nonfullInclusion (nonfullInclusion ⋙ ordinaryDiagram) :=
  diagramCompletionObj _ _ ordinaryDiagram (Iso.refl _)

/-- Strictification applies to the whole completion groupoid of this nonfull example. -/
def nonfullStrictificationEquivalence :
    StrictDiagramCompletion nonfullInclusion (nonfullInclusion ⋙ ordinaryDiagram) ≌
      DiagramCompletion nonfullInclusion (nonfullInclusion ⋙ ordinaryDiagram) :=
  strictDiagramCompletionEquivalence _ _ nonfullInclusion_object_injective

/-- The concrete nonfull example has an actual strict replacement. -/
def nonfullStrictReplacement :
    StrictDiagramCompletion nonfullInclusion (nonfullInclusion ⋙ ordinaryDiagram) :=
  diagramStrictification _ _ nonfullInclusion_object_injective nonfullCompletion

/-- A fixed shape whose two objects collide in the ambient shape. -/
def collapsedInclusion : Discrete Bool ⥤ Discrete PUnit :=
  Discrete.functor (fun _ => Discrete.mk PUnit.unit)

/-- Distinct fixed objects really collide; this is not an object-injective inclusion. -/
theorem collapsedInclusion_not_object_injective :
    ¬ Function.Injective collapsedInclusion.obj := by
  intro h
  have q := congrArg Discrete.as (h (a₁ := Discrete.mk false) (a₂ := Discrete.mk true) rfl)
  cases q

/-- Distinct Boolean objects of mathlib's codiscrete category are still isomorphic. -/
def collidingFixed : Discrete Bool ⥤ Codiscrete Bool :=
  Codiscrete.functor Discrete.as

/-- Test outside the inclusion hypothesis of Theorem 8.12. Choosing false at the collapsed vertex
allows isomorphic identifications with both prescribed Booleans. -/
def collapsedDiagram : Discrete PUnit ⥤ Codiscrete Bool :=
  Codiscrete.functor (fun _ => false)

/-- A genuine nonstrict completion exists because the prescribed objects are isomorphic. -/
def collapsedCompletion : DiagramCompletion collapsedInclusion collidingFixed :=
  diagramCompletionObj _ _ collapsedDiagram Codiscrete.natIso

/-- No diagram can literally restrict to both prescribed distinct objects. -/
theorem collidingFixed_strict_isEmpty :
    IsEmpty (StrictDiagramCompletion collapsedInclusion collidingFixed) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨h, _⟩ := S.property
  have hf := congrArg (fun F : Discrete Bool ⥤ Codiscrete Bool =>
    (F.obj (Discrete.mk false)).as) h
  have ht := congrArg (fun F : Discrete Bool ⥤ Codiscrete Bool =>
    (F.obj (Discrete.mk true)).as) h
  change (S.obj.fst.of.obj (Discrete.mk PUnit.unit)).as = false at hf
  change (S.obj.fst.of.obj (Discrete.mk PUnit.unit)).as = true at ht
  have q : false = true := hf.symm.trans ht
  cases q

/-- Dropping object injectivity can prevent any strictification equivalence,
even though the original completion groupoid is inhabited. -/
theorem collidingFixed_no_strictification :
    ¬ Nonempty (StrictDiagramCompletion collapsedInclusion collidingFixed ≌
      DiagramCompletion collapsedInclusion collidingFixed) := by
  rintro ⟨e⟩
  exact collidingFixed_strict_isEmpty.false (e.inverse.obj collapsedCompletion)

end SHIGURE.ConstrainedChanges.DiagramStrictificationExamples
