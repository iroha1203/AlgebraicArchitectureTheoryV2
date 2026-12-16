import Formal.SHIGURE.Part4.Ariadne.CarriedExample
import Formal.SHIGURE.Part4.Ariadne.CarriedPhysical

/-! # Detecting a change of origin in the conditional family of Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne.ThreeExample
open CategoryTheory ActionRule
attribute [local instance] ActionRule.output

/-- The same repair with the original choice of coordinates. -/
def unchanged : Carried.Recorded frame layout ∅ :=
  includeRecord _ _ _ _ (affineRecord (0 : selection.C0) repair.solve)

/-- Change only the presentation label, keeping the original comparison trivial. -/
def relabel : unchanged ⟶ changeAtTarget :=
  liftComparison _ _ ((comparisonEquiv _ _).symm
    ⟨(Comparison.identity unchanged.fst.fst.obj).raw, fun _ _ => rfl⟩)

/-- The transported forbidden operation has the nonzero correction. -/
theorem change_operation :
    selection.act (Carried.displayed changeAtTarget edge 0) = tau := by
  have h := (Carried.displayed_edge changeAtTarget edge).symm.trans change_displayed
  rw [base_eq_id, Category.id_comp] at h
  exact h

/-- Nothing has changed in the original diagram. -/
theorem relabel_beta (x : Vertex) :
    ((Carried.triples frame layout ∅).map relabel).beta.app x = 1 := rfl

/-- The comparison of displayed diagrams recovers the nonzero target translation. -/
theorem relabel_gamma :
    ((Carried.triples frame layout ∅).map relabel).gamma.hom.app (Shape.vertex cells .q) =
      tau := by
  rw [Carried.gamma_app, Carried.gamma_zero]
  change selection.act (shift .q + 0 - 0) = tau
  rw [add_zero, sub_zero]
  rfl

end SHIGURE.Ariadne.ThreeExample
