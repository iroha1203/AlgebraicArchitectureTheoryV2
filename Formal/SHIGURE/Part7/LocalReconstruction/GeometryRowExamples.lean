import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRows
import Formal.SHIGURE.Part7.LocalReconstruction.GraphExamples

/-! # Which comparisons need inverse graphs in Example 22.2b?

## Implementation notes

The two-point carrier, unary operation, relation, partial operation and
quantity are those of the Part 1 models of `GraphExamples`. The same
structure map passes a directed comparison and fails the backward test.
The identity on the same carrier passes both inverse tests.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.RowExamples

open GraphExamples

/-- The comparison on the actual two-point carriers, read as a directed graph. -/
def directed : (Rows.graph Bool Bool).Data :=
  FunctionGraph.ofFun (collapse.onSort ())

/-- A source map need not separate two distinct inputs. -/
theorem directed_outputs :
    (Rows.graph Bool Bool).assemble directed false = false ∧
    (Rows.graph Bool Bool).assemble directed true = false :=
  ⟨FunctionGraph.value_ofFun (collapse.onSort ()) false,
    FunctionGraph.value_ofFun (collapse.onSort ()) true⟩

/-- The identity on the same two carriers passes both inverse equations. -/
theorem identity_valid :
    Rows.InversePair (((Rows.graph Bool Bool).assemble (FunctionGraph.ofFun id)),
      (Rows.graph Bool Bool).assemble (FunctionGraph.ofFun id)) := by
  change Rows.InversePair (FunctionGraph.value (FunctionGraph.ofFun (id : Bool → Bool)),
    FunctionGraph.value (FunctionGraph.ofFun (id : Bool → Bool)))
  exact ⟨fun b => by simp, fun b => by simp⟩

/-- No choice of inverse graph makes the directed comparison explicit. -/
theorem collapse_rejected (b : (Rows.graph Bool Bool).Data) :
    ¬ Rows.InversePair ((Rows.graph Bool Bool).assemble directed,
      (Rows.graph Bool Bool).assemble b) := by
  intro h
  have e := congrArg ((Rows.graph Bool Bool).assemble b)
    (directed_outputs.1.trans directed_outputs.2.symm)
  exact Bool.false_ne_true ((h.1 false).symm.trans (e.trans (h.1 true)))

/-- A valid explicit comparison retains every original slot in the two directions. -/
theorem identity_recovered :
    let t : (Rows.bijection Bool Bool).Data :=
      ⟨(FunctionGraph.ofFun id, FunctionGraph.ofFun id), identity_valid⟩
    (Rows.bijection Bool Bool).assemble t = Equiv.refl Bool := by
  intro t
  apply Equiv.ext
  exact FunctionGraph.value_ofFun id

end SHIGURE.Reconstruction.Geometry.RowExamples
