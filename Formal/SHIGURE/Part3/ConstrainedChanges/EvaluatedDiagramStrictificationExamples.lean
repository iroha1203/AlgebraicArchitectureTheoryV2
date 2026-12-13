import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedDiagramStrictification
import Formal.SHIGURE.Part3.ConstrainedChanges.CoconeCompletion
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-! # Strict and twisted squares in Example 8.13

The same square has two fixed identifications and a cyclic record comparison.
Strictification preserves its nonidentity loop.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits
attribute [local instance] strictExpandedDiagramRecordsGroupoid

namespace EvaluatedDiagramStrictificationExamples

/-- A span plus its new terminal apex is the actual square shape of Example 8.13. -/
abbrev squareShape := WithTerminal WalkingSpan

/-- The two fixed square edges form the original span subcategory. -/
def inclusion : WalkingSpan ⥤ squareShape := WithTerminal.incl

/-- The original inclusion is object-injective, as required by the actual D1 theorem. -/
theorem inclusion_injective : Function.Injective inclusion.obj := by
  intro x y h
  exact WithTerminal.of.inj h

/-- The independent actual square has Bool at all four vertices and identities on every edge. -/
def square : squareShape ⥤ Type := (Functor.const squareShape).obj Bool

/-- Its actual fixed diagram retains the two original Bool identity edges. -/
def fixedSquare : WalkingSpan ⥤ Type := inclusion ⋙ square

/-- Original records have a nontrivial cyclic witness loop, which the diagram forgetful functor does not identify with an extra object. -/
abbrev WitnessRecords := SingleObj (Multiplicative (ZMod 2))

/-- Each original record independently selects the same actual square; all original witness comparisons are retained. -/
def squareRecords : WitnessRecords ⥤ Core (squareShape ⥤ Type) :=
  (Functor.const WitnessRecords).obj (Core.mk square)

/-- The nonidentity Bool bijection used only in the specified fixed identification. -/
def flip : fixedSquare ≅ fixedSquare :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    (⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)) (by
      intro i l f
      funext x
      rfl)

/-- The displayed identity fixed identification gives a genuine strict hatted square record. -/
def plain : ExpandedDiagramRecords inclusion fixedSquare squareRecords :=
  ⟨SingleObj.star _, diagramCompletionObj inclusion fixedSquare square (Iso.refl _), Iso.refl _⟩

/-- The same independent record and actual square may have the nonidentity fixed identification. -/
def twisted : ExpandedDiagramRecords inclusion fixedSquare squareRecords :=
  ⟨SingleObj.star _, diagramCompletionObj inclusion fixedSquare square flip, Iso.refl _⟩

/-- Positive strictness instance for the actual new hatted-square predicate. -/
theorem plain_strict : IsStrictExpandedDiagram inclusion fixedSquare squareRecords plain := ⟨rfl, rfl⟩

/-- The same underlying square with its original flipped α fails strictness. -/
theorem twisted_not_strict : ¬ IsStrictExpandedDiagram inclusion fixedSquare squareRecords twisted := by
  rintro ⟨h, same⟩
  cases h
  have atFalse := congrArg (fun z : inclusion ⋙ square ≅ fixedSquare =>
    z.hom.app WalkingSpan.zero false) same
  change true = false at atFalse
  exact Bool.noConfusion atFalse

/-- Evaluation reads the specified original α at the actual lower-left fixed square vertex. -/
def identificationEvaluation : OriginalDiagramRecordFiber inclusion fixedSquare squareRecords ⥤ Discrete Bool where
  obj x := ⟨x.iso.hom.iso.hom.app WalkingSpan.zero false⟩
  map {x y} f := eqToHom (congrArg Discrete.mk (by
    have natural := endpointFiber_hom_condition (squareRecords ⋙ diagramRestriction inclusion) (Core.mk fixedSquare) f
    have value := congrArg
      (fun g : (squareRecords ⋙ diagramRestriction inclusion).obj x.fst ⟶ Core.mk fixedSquare =>
        g.iso.hom.app WalkingSpan.zero false) natural
    exact value.symm))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The identity α evaluates to the original false point. -/
theorem plain_evaluation :
    ((expandedDiagramEvaluation inclusion fixedSquare squareRecords identificationEvaluation).obj plain).as = false := rfl

/-- Changing only α changes the actual hatted evaluation to true. -/
theorem twisted_evaluation :
    ((expandedDiagramEvaluation inclusion fixedSquare squareRecords identificationEvaluation).obj twisted).as = true := rfl

/-- The actual original cyclic witness gives a nonidentity hatted comparison of the same square. -/
def witnessLoop : plain ⟶ plain :=
  ⟨Multiplicative.ofAdd (1 : ZMod 2), 𝟙 _, by simp [squareRecords]⟩

/-- The record component is genuinely nontrivial before strictification. -/
theorem witnessLoop_nonidentity : witnessLoop ≠ 𝟙 plain := by
  intro same
  have value := congrArg (fun f : plain ⟶ plain => Multiplicative.toAdd f.fst) same
  change (1 : ZMod 2) = 0 at value
  exact one_ne_zero value

/-- The whole original nontrivial witness loop remains nontrivial in the actual strict completion presentation. -/
theorem strict_witnessLoop_nonidentity :
    (strictifyExpandedDiagramRecords inclusion fixedSquare squareRecords inclusion_injective).map witnessLoop ≠ 𝟙 _ := by
  intro same
  have sameMaps := same.trans
    ((strictifyExpandedDiagramRecords inclusion fixedSquare squareRecords inclusion_injective).map_id plain).symm
  have value := congrArg
    (fun f : (strictifyExpandedDiagramRecords inclusion fixedSquare squareRecords inclusion_injective).obj plain ⟶
        (strictifyExpandedDiagramRecords inclusion fixedSquare squareRecords inclusion_injective).obj plain => f.hom.fst) sameMaps
  change ((strictifyExpandedDiagramRecords inclusion fixedSquare squareRecords inclusion_injective).map witnessLoop).hom.fst =
    ((strictifyExpandedDiagramRecords inclusion fixedSquare squareRecords inclusion_injective).map (𝟙 plain)).hom.fst at value
  simp only [strictifyExpandedDiagramRecords_record] at value
  have point := congrArg Multiplicative.toAdd value
  change (1 : ZMod 2) = 0 at point
  exact one_ne_zero point

end EvaluatedDiagramStrictificationExamples
end SHIGURE.ConstrainedChanges
