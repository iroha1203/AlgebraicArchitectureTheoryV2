import Formal.SHIGURE.Part3.ConstrainedChanges.NativeAdmissibleRuleFamily
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeCommaFields
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeStructureFields

/-! # Native state graphs for raw rule outputs (Setting 22.4)

## Implementation notes

The target display in Part 3 reindexes the sorts of the raw target along
the interpretation. A semantic pullback would require the target Laws.
Use this display in the comma construction so that each state query is
typed even when a test fails. The pointwise category of types lets one
finite table mix graph slots from arbitrary sorts. The two identity tests
on comparisons apply to the endpoint maps, leaving all state graphs
available for the subsequent preservation test.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Relative.Fields

open CategoryTheory Geometry ConstrainedChanges

/-- Construction 22.1 for the maps between two carrier displays of
Definition 8.1, with no finiteness requirement on the sorts or carriers. -/
def carriers {I : Type u} (a b : I → Type u) : Rows.{u,u} (a ⟶ b) :=
  Rows.graphs a b

/-- In the pointwise category each graph bit tests the reconstructed
carrier map at the specified sort and input. -/
theorem carriers_graph_iff {I : Type u} {a b : I → Type u}
    (t : (carriers a b).Data) (s x y) :
    t.graph s x y ↔ (carriers a b).assemble t s x = y :=
  t.graph_iff s x y

/-- Equation (22.1) assembles to composition in the same pointwise
category in which Part 3 checks the comparison squares. -/
theorem carriers_comp {I : Type u} {a b c : I → Type u}
    (f : (carriers a b).Data) (g : (carriers b c).Data) :
    (carriers a c).assemble (MapTable.comp f g) =
      (carriers a b).assemble f ≫ (carriers b c).assemble g :=
  funext fun s => funext fun x => MapTable.apply_comp f g s x

variable {S T : Theory.{u}} (i : Interpretation S T)

/-- Setting 22.4 for any given native interpretation. Use the raw
structures on both sides and the state graph at each translated sort. -/
def nativeBase : Fields.{u+1,u,u} (PrimitiveRecords.Base
    (NativeRuleRecords.carrier S.signature) (NativeRuleRecords.targetCarrier i)) :=
  (comma (structures S.signature) (structures T.signature) carriers
    (NativeRuleRecords.carrier S.signature) (NativeRuleRecords.targetCarrier i)).core

/-- Recovering the state of the Part 3 record uses the unique output
of its local graph at every input, before either endpoint test. -/
theorem native_base_state (t : (nativeBase i).objects.Data) (s x) :
    ((nativeBase i).objects.assemble t).of.hom s x = t.2.apply s x :=
  rfl

/-- Theorem 22.5 at the native state component, including all negative
answers and all outputs of a noninjective state. -/
theorem native_base_graph (t : (nativeBase i).objects.Data) (s x y) :
    t.2.graph s x y ↔ ((nativeBase i).objects.assemble t).of.hom s x = y :=
  carriers_graph_iff t.2 s x y

/-- In a comparison of raw native outputs, fixing an entry of the source
comparison and an entry of the first state makes the other two graph
tests equivalent. The second comparison uses the translated sort. -/
theorem native_base_square (p q : (nativeBase i).objects.Data)
    (t : ((nativeBase i).arrows ((nativeBase i).objects.assemble p)
      ((nativeBase i).objects.assemble q)).Data) (s a b c d)
    (left : t.val.1.val.1.table.graph s a b) (state : p.2.graph s a c) :
    q.2.graph s b d ↔ t.val.1.val.2.table.graph (i.onSort s) c d := by
  have hl := (structures_graph t.val.1.val.1 s a b).mp left
  have hs := (native_base_graph i p s a c).mp state
  subst b c
  refine (native_base_graph i q s _ d).trans (Iff.trans ?_
    (structures_graph t.val.1.val.2 (i.onSort s) _ d).symm)
  exact eq_iff_eq_cancel_right.mpr (congrFun (congrFun t.val.1.property s) a)

open GraphExamples

/-- Two state graphs on the same actual endpoints of Construction 22.1.
The value `true` is permitted in the raw record despite the named constant. -/
private def constantState (b : Bool) : PrimitiveRecords.Base
    (NativeRuleRecords.carrier theory.signature)
    (NativeRuleRecords.targetCarrier (Interpretation.identity theory)) :=
  ⟨⟨data false, data true, fun _ _ => b⟩⟩

/-- The identity square on the collapse has local comparison tables.
Changing the state to the other constant destroys every such square,
since a target comparison must preserve the named value `false`. -/
theorem native_base_comparison_test :
    Nonempty (((nativeBase (Interpretation.identity theory)).arrows
      (constantState false) (constantState false)).Data) ∧
    ¬ Nonempty (((nativeBase (Interpretation.identity theory)).arrows
      (constantState false) (constantState true)).Data) := by
  let p := nativeBase (Interpretation.identity theory)
  refine ⟨⟨(p.arrows _ _).assemble.symm (𝟙 _)⟩, ?_⟩
  rintro ⟨t⟩
  let f := ((p.arrows (constantState false) (constantState true)).assemble t).iso.hom
  have h := congrFun (congrFun f.w ()) false
  exact Bool.false_ne_true (h.trans (f.right.quantity_comm () Assignment.empty)).symm

end SHIGURE.Reconstruction.Relative.Fields
