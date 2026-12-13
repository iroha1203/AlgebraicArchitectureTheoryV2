import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedObservation
import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedQuotientInterpretations

/-! # The designated observation equation on native Copying sections -/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory.DesignatedObservation

open AlgebraicGeometry CategoryTheory CopyingTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K} {r : K.SortType}
  {X : Scheme.{u}} {data : SheafStructure K (Scheme.zariskiTopology.over X)}

/-- Restrict a fixed Copying model to the designated observation names to evaluate the last equation
of Construction 7.5. -/
private def namedReduct (o : DesignatedObservation P r)
    (A : FixedCopyingModel P.names data) :=
  Copying.restrictDeclarations o.names A.model.obj

/-- Combine the designated output sort with the fixed reduct equality to read observations in the
shared sheaf of Construction 7.5. -/
private def copyingValueEq (o : DesignatedObservation P r)
    (A : FixedCopyingModel P.names data) :
    (namedReduct o A).carrier ObservationSort.value = data.carrier r :=
  (congrArg A.model.obj.carrier o.valueSort).trans (A.carrier_eq r)

/-- Read the original designated operation on the native sheaf over every test
object, with its output in the prescribed value sheaf. -/
def readCopying (o : DesignatedObservation P r) (A : FixedCopyingModel P.names data)
    (U : (Over X)ᵒᵖ)
    (x : (A.model.obj.carrier (o.names.onSort ObservationSort.state)).val.obj U) :
    (data.carrier r).val.obj U :=
  cast (congrArg (fun C => C.val.obj U) (copyingValueEq o A))
    (((namedReduct o A).sections U).total PUnit.unit (Assignment.cons x Assignment.empty))

/-- For equal sheaves, compute the induced map on sections as a cast to simplify the fixed output
equation of Construction 7.5. -/
private theorem eqToHom_section {A B : Sheaf (Scheme.zariskiTopology.over X) (Type u)}
    (same : A = B) (U : (Over X)ᵒᵖ) (x : A.val.obj U) :
    (eqToHom same).val.app U x = cast (congrArg (fun C => C.val.obj U) same) x := by
  cases same
  rfl

/-- An original fixed-model arrow preserves the designated observation on
every section of every test object. -/
theorem readCopying_map (o : DesignatedObservation P r)
    {A B : FixedCopyingModel P.names data} (g : FixedCopyingModel.Hom A B)
    (U : (Over X)ᵒᵖ)
    (x : (A.model.obj.carrier (o.names.onSort ObservationSort.state)).val.obj U) :
    o.readCopying B U ((g.modelHom.hom.onSort (o.names.onSort ObservationSort.state)).val.app U x) =
      o.readCopying A U x := by
  let m := (Copying.restrictDeclarationsMap o.names g.modelHom.hom).sections U
  have preserves := m.total_comm PUnit.unit (Assignment.cons x Assignment.empty)
  simp only [Assignment.map_cons, Assignment.map_empty] at preserves
  change (g.modelHom.hom.onSort (o.names.onSort ObservationSort.value)).val.app U
      (((namedReduct o A).sections U).total PUnit.unit (Assignment.cons x Assignment.empty)) =
    ((namedReduct o B).sections U).total PUnit.unit
      (Assignment.cons ((g.modelHom.hom.onSort (o.names.onSort ObservationSort.state)).val.app U x)
        Assignment.empty) at preserves
  unfold readCopying
  rw [← preserves, g.shared_output r o.valueSort, eqToHom_section, cast_cast]

variable {o : DesignatedObservation P r} {p : DesignatedObservation Q r}
  {i : Interpretation P.theory Q.theory}

/-- The same typed designated symbols are compatible in the actual theory quotient. -/
def CopyingCompatible (o : DesignatedObservation P r) (p : DesignatedObservation Q r)
    (i : Interpretation P.theory Q.theory) : Prop :=
  o.names.ambientHom ≫ Theory.ofInterpretation i = p.names.ambientHom

/-- Compatibility identifies the real target state sort before choosing a state map. -/
theorem copyingState_eq (kept : o.CopyingCompatible p i) :
    i.onSort (o.names.onSort ObservationSort.state) = p.names.onSort ObservationSort.state := by
  change o.names.ambientHom ≫ Theory.ofInterpretation i = p.names.ambientHom at kept
  have sorted := congrArg Theory.sortMap kept
  rw [Theory.sortMap_comp, SignatureNames.ambientHom_sortMap,
    SignatureNames.ambientHom_sortMap, Theory.sortMap_ofInterpretation] at sorted
  exact congrFun sorted ObservationSort.state

/-- The entire native observation reduct of pullback is that of the
designated target. The quotient equality permits nonliteral translations. -/
theorem copyingReduct_pullback (kept : o.CopyingCompatible p i)
    (B : FixedCopyingModel Q.names data) :
    Copying.restrictDeclarations o.names ((pullback i X).obj B.model).obj =
      Copying.restrictDeclarations p.names B.model.obj := by
  let l := o.names.toInterpretation (T := P.theory)
  let r' := p.names.toInterpretation (T := Q.theory)
  have equiv : (i.comp l).Equivalent r' :=
    (Theory.ofInterpretation_eq_iff _ _).mp ((Theory.ofInterpretation_comp l i).symm.trans kept)
  calc
    _ = ((pullback l X).obj ((pullback i X).obj B.model)).obj :=
      (named_pullback_reduct o.names ((pullback i X).obj B.model)).symm
    _ = ((pullback (i.comp l) X).obj B.model).obj :=
      congrArg (fun F : Models Q.theory X ⥤ Models observationSignature.emptyTheory X =>
        (F.obj B.model).obj) (pullback_composition l i)
    _ = ((pullback r' X).obj B.model).obj :=
      congrArg (fun F : Models Q.theory X ⥤ Models observationSignature.emptyTheory X =>
        (F.obj B.model).obj) (pullback_equivalent _ _ equiv)
    _ = _ := named_pullback_reduct p.names B.model

/-- Given equal section structures and a common value type, transport the input before comparing the
two readings in Construction 7.5. -/
private theorem readCopying_congr {M N : Structure observationSignature.{u}} (same : M = N)
    {V : Type u} (valueM : M.carrier ObservationSort.value = V)
    (valueN : N.carrier ObservationSort.value = V)
    (state : M.carrier ObservationSort.state = N.carrier ObservationSort.state)
    (x : M.carrier ObservationSort.state) :
    cast valueN (N.total PUnit.unit (Assignment.cons (cast state x) Assignment.empty)) =
      cast valueM (M.total PUnit.unit (Assignment.cons x Assignment.empty)) := by
  subst N
  rfl

/-- The state section of the actual pullback, reindexed to the designated
target state sort. -/
def copyingTargetState (o : DesignatedObservation P r) (p : DesignatedObservation Q r)
    {i : Interpretation P.theory Q.theory} (B : FixedCopyingModel Q.names data)
    (state : i.onSort (o.names.onSort ObservationSort.state) = p.names.onSort ObservationSort.state)
    (U : (Over X)ᵒᵖ)
    (y : (((pullback i X).obj B.model).obj.carrier (o.names.onSort ObservationSort.state)).val.obj U) :
    (B.model.obj.carrier (p.names.onSort ObservationSort.state)).val.obj U :=
  cast (congrArg (fun s => (B.model.obj.carrier s).val.obj U) state) y

/-- Setting 7.1's actual observation evaluation on every fixed native target
and every section of its pullback. -/
def CopyingEvaluationCompatible (o : DesignatedObservation P r) (p : DesignatedObservation Q r)
    (i : Interpretation P.theory Q.theory)
    (data : SheafStructure K (Scheme.zariskiTopology.over X))
    (state : i.onSort (o.names.onSort ObservationSort.state) = p.names.onSort ObservationSort.state) :
    Prop :=
  ∀ (B : FixedCopyingModel Q.names data)
    (fixedB : Copying.restrictDeclarations P.names.val ((pullback i X).obj B.model).obj = data)
    (U : (Over X)ᵒᵖ)
    (y : (((pullback i X).obj B.model).obj.carrier (o.names.onSort ObservationSort.state)).val.obj U),
    p.readCopying B U (o.copyingTargetState p B state U y) =
      o.readCopying (fixedPullbackEndpoint i P.names data B.model fixedB) U y

/-- The quotient observation triangle suffices for the actual semantic
evaluation after pullback. -/
theorem copyingEvaluation_of_compatible (kept : o.CopyingCompatible p i)
    (data : SheafStructure K (Scheme.zariskiTopology.over X)) :
    o.CopyingEvaluationCompatible p i data (copyingState_eq kept) := by
  intro B fixedB U y
  unfold readCopying copyingTargetState
  exact readCopying_congr
    (congrArg (fun D : SheafStructure observationSignature (Scheme.zariskiTopology.over X) =>
      D.sections U) (copyingReduct_pullback kept B)) _ _ _ _

variable {state : i.onSort (o.names.onSort ObservationSort.state) = p.names.onSort ObservationSort.state}

/-- Construction 7.5's sixth equation for every actual fixed native arrow
under the semantic observation evaluation of Setting 7.1. -/
theorem readCopying_fixedHom_of_evaluation
    (evaluates : o.CopyingEvaluationCompatible p i data state)
    {A : FixedCopyingModel P.names data} {B : FixedCopyingModel Q.names data}
    {fixedB : Copying.restrictDeclarations P.names.val ((pullback i X).obj B.model).obj = data}
    (g : FixedCopyingModel.Hom A (fixedPullbackEndpoint i P.names data B.model fixedB))
    (U : (Over X)ᵒᵖ)
    (x : (A.model.obj.carrier (o.names.onSort ObservationSort.state)).val.obj U) :
    p.readCopying B U (o.copyingTargetState p B state U
        ((g.modelHom.hom.onSort (o.names.onSort ObservationSort.state)).val.app U x)) =
      o.readCopying A U x :=
  (evaluates B fixedB U ((g.modelHom.hom.onSort (o.names.onSort ObservationSort.state)).val.app U x)).trans
    (o.readCopying_map g U x)

/-- The sixth equation reads the whole original primitive carrier map under
the same semantic evaluation, via the existing fixed-Hom equivalence. -/
theorem readCopying_fixedPrimitive_of_evaluation
    (evaluates : o.CopyingEvaluationCompatible p i data state)
    {A : FixedCopyingModel P.names data} {B : FixedCopyingModel Q.names data}
    {fixedB : Copying.restrictDeclarations P.names.val ((pullback i X).obj B.model).obj = data}
    (H : FixedPrimitiveModelMap i P.names data A B.model fixedB)
    (U : (Over X)ᵒᵖ)
    (x : (A.model.obj.carrier (o.names.onSort ObservationSort.state)).val.obj U) :
    p.readCopying B U (o.copyingTargetState p B state U
        ((H.val.val (o.names.onSort ObservationSort.state)).val.app U x)) =
      o.readCopying A U x :=
  readCopying_fixedHom_of_evaluation (A := A) (B := B) evaluates
    (fixedPrimitiveHomEquiv i P.names data A B.model fixedB H) U x

/-- The quotient triangle gives the sixth equation for every fixed Hom
through its semantic evaluation consequence. -/
theorem readCopying_fixedHom (kept : o.CopyingCompatible p i)
    (shared : PreservesSharedTheoryTriangle (Theory.ofInterpretation i) P.names Q.names)
    {A : FixedCopyingModel P.names data} {B : FixedCopyingModel Q.names data}
    (g : FixedCopyingModel.Hom A (fixedQuotientEndpoint shared B))
    (U : (Over X)ᵒᵖ)
    (x : (A.model.obj.carrier (o.names.onSort ObservationSort.state)).val.obj U) :
    p.readCopying B U
        (cast (congrArg (fun s => (B.model.obj.carrier s).val.obj U) (copyingState_eq kept))
          ((g.modelHom.hom.onSort (o.names.onSort ObservationSort.state)).val.app U x)) =
      o.readCopying A U x :=
  readCopying_fixedHom_of_evaluation (A := A) (B := B)
    (fixedB := (fixedQuotientEndpoint shared B).fixed) (copyingEvaluation_of_compatible kept data) g U x

/-- The same equation reads the actual primitive carrier family, on every
section, through the existing whole fixed-Hom equivalence. -/
theorem readCopying_fixedPrimitive (kept : o.CopyingCompatible p i)
    (shared : PreservesSharedTheoryTriangle (Theory.ofInterpretation i) P.names Q.names)
    {A : FixedCopyingModel P.names data} {B : FixedCopyingModel Q.names data}
    (H : FixedPrimitiveModelMap i P.names data A B.model
      (fixedQuotientEndpoint shared B).fixed)
    (U : (Over X)ᵒᵖ)
    (x : (A.model.obj.carrier (o.names.onSort ObservationSort.state)).val.obj U) :
    p.readCopying B U
        (cast (congrArg (fun s => (B.model.obj.carrier s).val.obj U) (copyingState_eq kept))
          ((H.val.val (o.names.onSort ObservationSort.state)).val.app U x)) =
      o.readCopying A U x :=
  readCopying_fixedPrimitive_of_evaluation (A := A) (B := B)
    (fixedB := (fixedQuotientEndpoint shared B).fixed) (copyingEvaluation_of_compatible kept data) H U x

end SHIGURE.SemanticChanges.NativeSetFixedTheory.DesignatedObservation
