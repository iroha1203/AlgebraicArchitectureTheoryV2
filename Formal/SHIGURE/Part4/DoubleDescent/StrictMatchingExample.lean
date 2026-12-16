import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingAssembly
import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingPin
import Formal.SHIGURE.Part1.ContextExamples

/-! # Fixing two unary operations and a collapse in Proposition 10.10 -/

noncomputable section
namespace SHIGURE.StrictMatching.Example
open CategoryTheory DeclarationContext Chapter3.OmittedLaw
universe u

/-- The two constants of Chapter 3 as a native model, without the inverse Law. -/
def original := (Selected.readFunctor withoutLaw).obj primitiveModel

/-- The collapse on the actual ordinary model. -/
def arrow : original ⟶ original := (Selected.readFunctor withoutLaw).map collapse

/-- Fix both constants and the nonidentity collapse. -/
def prescribed := pin original arrow

/-- The two constant operations are distinguished from the identity operations.
The fixed arrow is distinguished from the identity of the original model. -/
theorem contrast :
    fixed prescribed original ∧ fixedMap prescribed arrow ∧
      ¬ fixed prescribed ((Selected.readFunctor withoutLaw).obj
        (fullModel.restrict withoutLaw_le_whole)) ∧ ¬ fixedMap prescribed (𝟙 original) := by
  unfold prescribed
  rw [pin_iff, pin_map_iff, pin_iff, pin_map_iff]
  refine ⟨rfl, rfl, fun h => ?_, fun h => collapse_ne_id ?_⟩
  · apply no_global_model
    have k := congrArg (Selected.writeFunctor withoutLaw).obj h
    change (Selected.readFunctor withoutLaw ⋙ Selected.writeFunctor withoutLaw).obj _ =
      (Selected.readFunctor withoutLaw ⋙ Selected.writeFunctor withoutLaw).obj _ at k
    rw [Selected.read_comp_write] at k
    change fullModel.restrict withoutLaw_le_whole = primitiveModel at k
    refine ⟨fullModel, fun i => ?_⟩
    exact (fullModel.restrict_comp withoutLaw_le_whole (primitiveCover.subset i)).symm.trans
      ((congrArg (fun X : Models withoutLaw => X.restrict (primitiveCover.subset i)) k).trans
        (primitiveModel_restrict i))
  · let F := Selected.readFunctor withoutLaw
    let G := Selected.writeFunctor withoutLaw
    have e : F.map collapse = F.map (𝟙 primitiveModel) := h.symm.trans (F.map_id _).symm
    have t : (F ⋙ G).map collapse = (F ⋙ G).map (𝟙 primitiveModel) := congrArg G.map e
    rw [show F ⋙ G = 𝟭 _ from Selected.read_comp_write withoutLaw] at t
    exact t

/-- Glue the restrictions of the nonidentity collapse with both constant
operations fixed. The assembled map retains its prescribed components. -/
theorem assemble :
    let A := primitiveCover.ordinaryRead.obj original
    let M := primitiveCover.ordinaryGlue.obj A
    ∃! g : M ⟶ M, fixedMap prescribed g ∧ ∀ i,
      (Selected.modelRestriction (primitiveCover.subset i)).map g ≍
        (Selected.modelRestriction (primitiveCover.subset i)).map arrow := by
  have h : ∀ i, fixed prescribed ((primitiveCover.ordinaryRead.obj original).pieceModel i) := by
    intro i
    rw [primitiveCover.ordinaryRead_obj]
    exact cut prescribed (primitiveCover.subset i) ((pin_iff _ _ _).mpr rfl)
  have r := strict_union prescribed primitiveCover (primitiveCover.ordinaryRead.map arrow) h h
    (fun i => by
      rw [primitiveCover.ordinaryRead_map]
      exact cut_map prescribed (primitiveCover.subset i) ((pin_map_iff _ _ _).mpr rfl))
  simpa only [primitiveCover.ordinaryRead_map] using r.2.2

end SHIGURE.StrictMatching.Example
