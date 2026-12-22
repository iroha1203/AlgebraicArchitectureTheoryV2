import Formal.SHIGURE.Part4.Ariadne.CarriedModels
import Formal.SHIGURE.Part7.LocalReconstruction.RepairNativeGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.RepairRecorded

/-! # Native graphs in the translated presentation of Proposition 11.5a

## Implementation notes

The displayed operations are another active model. Reading all its
symbols and maps as in Theorem 22.2 gives both directions of the change
of origins and the conjugated comparison. Evaluating their graphs at
zero recovers the displayed coordinates of §22.3. In particular the
pinned identification uses the inverse graph.
-/

noncomputable section

universe u v w t i j m n s r

namespace SHIGURE.Reconstruction.RepairRule.Native

open CategoryTheory Quiver Ariadne

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}
  {L : Layout K} {S T : Set L.Candidate}

open ActionRule ActionData
attribute [local instance] ActionRule.output

/-- Every edge entry is the native graph of the shifted model. -/
theorem displayed_graph (A : Table.Marked H L S) (e : Edge V) (b : R.A e.1) (z : R.A e.2.1) :
    let M := Carried.model (Table.recorded A)
    ((reading H).obj M).tables.graph (.total (.step e))
      (assign H M.toActionData b) ⟨z⟩ ↔ (Table.displayed A).graph e b z := by
  intro M
  rw [symbol_graph M (.step e), MapTable.graph_iff, Table.displayed_apply]
  rfl

/-- The forward graph of the chosen change retains the entire shift function. -/
theorem origin_graph (A : Table.Marked H L S) (x : V) (b z : R.A x) :
    ((reading H).mapIso (Carried.modelChange (Table.recorded A))).hom.table.graph
      (sort H x) ⟨b⟩ ⟨z⟩ ↔ b + A.tags.value x = z :=
  map_entry H (Carried.modelChange (Table.recorded A)).hom x b z

/-- The inverse graph determines the fixed identification with its negative sign. -/
theorem origin_inverse (A : Table.Marked H L S) (x : V) (b z : R.A x) :
    ((reading H).mapIso (Carried.modelChange (Table.recorded A))).inv.table.graph
      (sort H x) ⟨b⟩ ⟨z⟩ ↔ b - A.tags.value x = z := by
  refine (map_entry H (Carried.modelChange (Table.recorded A)).inv x b z).trans ?_
  change b - ((0 : R.A x) + A.tags.value x) = z ↔ _
  rw [zero_add]

variable {A B : Table.Marked H L S}

/-- The forward comparison in displayed coordinates is the complete gamma graph. -/
theorem gamma_graph (f : A ⟶ B) (x : V) (b z : R.A x) :
    ((reading H).mapIso (Carried.modelComparison (Table.recordedHom f))).hom.table.graph
      (sort H x) ⟨b⟩ ⟨z⟩ ↔ (Table.gamma f).graph x b z := by
  rw [(Table.gamma f).graph_iff, Table.gamma_apply]
  exact map_entry H (Carried.modelComparison (Table.recordedHom f)).hom x b z

/-- The inverse graph translates by the negative of the displayed origin value. -/
theorem gamma_inverse (f : A ⟶ B) (x : V) (b z : R.A x) :
    ((reading H).mapIso (Carried.modelComparison (Table.recordedHom f))).inv.table.graph
      (sort H x) ⟨b⟩ ⟨z⟩ ↔ b - (Table.gamma f).apply x 0 = z := by
  rw [Table.gamma_apply]
  exact map_entry H (Carried.modelComparison (Table.recordedHom f)).inv x b z

/-- The square of the two changes of presentation holds as an equality of
native local isomorphisms, with every component and its inverse. -/
theorem gamma_square (f : A ⟶ B) :
    (reading H).mapIso (Carried.modelChange (Table.recorded A)) ≪≫
      (reading H).mapIso (Carried.modelComparison (Table.recordedHom f)) =
    (reading H).mapIso (targetIso (Table.recordedHom f).fst.fst) ≪≫
      (reading H).mapIso (Carried.modelChange (Table.recorded B)) := by
  rw [← Functor.mapIso_trans, Carried.model_square, Functor.mapIso_trans]

/-- Read the shifted edge at the origin in the assembled local model. -/
def shown (A : Table.Marked H L S) : R.C1 :=
  let M := Carried.model (Table.recorded A)
  fun e => (((reading H).obj M).assemble.obj.total (.step e)
    (assign H M.toActionData (0 : R.A e.1))).down

/-- Read a displayed comparison on the origin of every vertex. -/
def offset (f : A ⟶ B) : R.C0 :=
  fun x => (((reading H).mapIso (Carried.modelComparison (Table.recordedHom f))).hom.table.apply
    (sort H x) ⟨(0 : R.A x)⟩).down

/-- The assembled graph returns the correction of the displayed diagram. -/
theorem shown_entry (A : Table.Marked H L S) (e : Edge V) :
    shown A e = (Table.displayed A).apply e 0 := by
  rw [Table.displayed_apply]
  exact symbol_apply (Carried.model (Table.recorded A)) (.step e) (0 : R.A e.1)

/-- The comparison graph at zero gives the translation between the new origins. -/
theorem offset_entry (f : A ⟶ B) (x : V) :
    offset f x = (Table.gamma f).apply x 0 := by
  have h := (gamma_graph f x 0 _).mpr ((MapTable.graph_iff _ _ _ _).mpr rfl)
  rw [MapTable.graph_iff] at h
  exact congrArg ULift.down h

/-- The native origin values determine the displayed correction on all edges. -/
theorem shown_eq (A : Table.Marked H L S) :
    shown A = A.valid.solution.h.val + R.d0 A.tags.value :=
  (funext (shown_entry A)).trans (Table.displayed_zero A)

/-- On a forbidden edge the displayed value is precisely the differential of the label. -/
theorem shown_forbidden (A : Table.Marked H L S) (e : L.Candidate) (he : e ∉ S) :
    shown A e.val = R.d0 A.tags.value e.val :=
  (shown_entry A e.val).trans (Table.displayed_forbidden A e he)

/-- The native gamma graph records both shifts and the physical comparison. -/
theorem offset_eq (f : A ⟶ B) (x : V) :
    offset f x = B.tags.value x + f.graph.apply x 0 - A.tags.value x :=
  (offset_entry f x).trans (Table.gamma_zero f x)

/-- The native graph of the displayed model persists under every permission inclusion. -/
theorem enlarge_displayed_model (i : S ⊆ T) (A : Table.Marked H L S) :
    (reading H).obj (Carried.model (Table.recorded ((Table.enlarge H R.A i).obj A))) =
      (reading H).obj (Carried.model (Table.recorded A)) := rfl

/-- Both directions of the translated comparison survive the change of permissions. -/
theorem enlarge_displayed_iso (i : S ⊆ T) (f : A ⟶ B) :
    (reading H).mapIso
      (Carried.modelComparison (Table.recordedHom ((Table.enlarge H R.A i).map f))) =
      (reading H).mapIso (Carried.modelComparison (Table.recordedHom f)) := rfl

end SHIGURE.Reconstruction.RepairRule.Native
