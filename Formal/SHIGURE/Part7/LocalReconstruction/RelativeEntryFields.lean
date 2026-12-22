import Formal.SHIGURE.Part3.ConstrainedChanges.VariableNativeRuleRecords
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeStructureFields
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeWordFields

/-! # Primitive fields of a native output record (Definition 8.1 and Setting 22.4)

## Implementation notes

First read the written interpretation and the two structures independently.
The recovered sort translation then specifies the output carrier for each
state graph. Keeping only the class of the interpretation would identify
distinct words. Using a morphism into a pulled-back model would require the
Law and preservation tests before the state queries could even be asked.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Relative.Fields

open Geometry ConstrainedChanges.VariableNativeRecords

/-- Setting 22.4 for the output type of Definition 8.1. Every source sort has
its own state graph, with no injectivity, inverse or preservation test. -/
def entries (S T : Theory.{u}) : Rows.{u+1,u+1} (Entry S T) :=
  let endpoints := (structures S.signature).objects.pair (structures T.signature).objects
  (((words S T).pair endpoints).next
    (V := fun p => ∀ s, p.2.1.carrier s → p.2.2.carrier (p.1.onSort s))
    (fun p => Rows.graphs p.2.1.carrier (fun s => p.2.2.carrier (p.1.onSort s)))).pack
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2.1, p.1.2.2, p.2⟩⟩
      invFun := fun e => ⟨(e.interpretation, e.change.X, e.change.Y), e.change.f⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {S T : Theory.{u}} (t : (entries S T).Data)

/-- The recovered record retains the actual replacement words of Setting 22.4
even when several translations represent the same theory map. -/
theorem entry_word :
    ((entries S T).assemble t).interpretation = (words S T).assemble t.1.1 := rfl

/-- Both primitive endpoints of Definition 8.1 come from their own tables.
In particular their written Laws can still be tested separately. -/
theorem entry_endpoints :
    ((entries S T).assemble t).change.X = (structures S.signature).objects.assemble t.1.2.1 ∧
    ((entries S T).assemble t).change.Y = (structures T.signature).objects.assemble t.1.2.2 :=
  ⟨rfl, rfl⟩

/-- The state graph in Setting 22.4 determines every recovered value, including
the exact output sort fixed by this entry's representative. -/
theorem entry_state_graph_iff (s x y) :
    t.2.graph s x y ↔ ((entries S T).assemble t).change.f s x = y :=
  t.2.graph_iff s x y

/-- At every occurrence on an arbitrary finite support of Construction 22.1,
the entry answers the same state query, including negative answers. -/
theorem entry_state_table_iff (F s x y h) :
    t.2.tables.entry F ⟨s, x, y⟩ h ↔ ((entries S T).assemble t).change.f s x = y :=
  (iff_of_eq (t.2.tables.value_eq F ⟨s, x, y⟩ h).symm).trans (entry_state_graph_iff t s x y)

end SHIGURE.Reconstruction.Relative.Fields
