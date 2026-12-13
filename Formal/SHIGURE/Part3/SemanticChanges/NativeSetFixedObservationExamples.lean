import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedObservation

/-! # Two distinguishable observation symbols with one prescribed value sort

Both unary observations read the same state sort and take values in the same
fixed Bool sort. A theory arrow can keep the fixed sort while switching the
designated observation. The identity on its actual pulled-back model provides
a state arrow for which the equation with the wrong designation fails.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory.ObservationExamples

open CategoryTheory

/-- The two observations share a domain and a fixed result sort. -/
def ambient : Signature where
  SortType := Bool
  Total := Bool
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity _ := ⟨[false], true⟩
  relInputs p := nomatch p
  partialArity p := nomatch p
  quantityArity p := nomatch p

/-- The shared fixed data includes only the result sort. -/
def values : Signature where
  SortType := Unit
  Total := PEmpty
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity p := nomatch p
  relInputs p := nomatch p
  partialArity p := nomatch p
  quantityArity p := nomatch p

/-- Include the value sort in the actual ambient signature. -/
def fixedNames : Subsignature values ambient where
  val := {
    onSort := fun _ => true
    onTotal := PEmpty.elim
    onRel := PEmpty.elim
    onPartial := PEmpty.elim
    onQuantity := PEmpty.elim
    totalArity f := PEmpty.elim f
    relInputs r := PEmpty.elim r
    partialArity p := PEmpty.elim p
    quantityArity q := PEmpty.elim q }
  property := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b _
      cases a
      cases b
      rfl
    all_goals intro p
    all_goals exact PEmpty.elim p

/-- The actual theory with its one shared fixed sort and two independent observation symbols. -/
def theory : ClosedFixedTheory values := ⟨ambient.emptyTheory, fixedNames⟩

/-- Both observations take values in the prescribed Bool carrier. -/
def prescribed : Structure values where
  carrier _ := Bool
  total p := nomatch p
  relation p := nomatch p
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity p := nomatch p

/-- Independent endpoint interpretations distinguish the two named observations at every input. -/
def targetStructure : Structure ambient where
  carrier _ := Bool
  total b _ := b
  relation p := nomatch p
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity p := nomatch p

/-- The target is the actual original model with its prescribed fixed value sort. -/
def target : theory.fixedModels prescribed where
  model := targetStructure.emptyModel
  fixed := by
    refine Structure.ext rfl ?_ ?_ ?_ ?_ ?_
    all_goals apply Function.hfunext rfl
    all_goals intro p
    all_goals exact PEmpty.elim p

/-- Choose either unary observation by its actual symbol. -/
def observation (b : Bool) : DesignatedObservation theory () where
  names := {
    onSort := fun s => match s with
      | .state => false
      | .value => true
    onTotal := fun _ => b
    onRel := PEmpty.elim
    onPartial := PEmpty.elim
    onQuantity := PEmpty.elim
    totalArity := fun _ => rfl
    relInputs r := PEmpty.elim r
    partialArity p := PEmpty.elim p
    quantityArity q := PEmpty.elim q }
  valueSort := rfl

/-- The two actual named readouts evaluate to different Booleans. -/
theorem read_target (b x : Bool) : (observation b).read target x = b := rfl

/-- Keep both sorts and send both observation names to the selected one. -/
def selectNames (b : Bool) : SignatureNames ambient ambient where
  onSort := id
  onTotal := fun _ => b
  onRel := PEmpty.elim
  onPartial := PEmpty.elim
  onQuantity := PEmpty.elim
  totalArity := fun _ => rfl
  relInputs r := PEmpty.elim r
  partialArity p := PEmpty.elim p
  quantityArity q := PEmpty.elim q

/-- Equality of all the named components determines a name map. -/
private theorem names_eq {S T : Signature} (f g : SignatureNames S T)
    (hs : f.onSort = g.onSort) (ht : f.onTotal = g.onTotal)
    (hr : f.onRel = g.onRel) (hp : f.onPartial = g.onPartial)
    (hq : f.onQuantity = g.onQuantity) : f = g := by
  cases f
  cases g
  cases hs
  cases ht
  cases hr
  cases hp
  cases hq
  rfl

/-- Each choice of observation gives a genuine arrow of the closed fixed theory. -/
def select (b : Bool) : theory ⟶ theory :=
  ClosedFixedTheory.Hom.mk (selectNames b).theoryHom (by
    change fixedNames.val.theoryHom ≫ (selectNames b).theoryHom = fixedNames.val.theoryHom
    rw [← SignatureNames.theoryHom_comp]
    apply congrArg (fun n : SignatureNames values ambient => n.theoryHom)
    apply names_eq
    · rfl
    all_goals funext p
    all_goals exact PEmpty.elim p)

/-- The observation triangle detects the exact target observation named by the interpretation. -/
theorem compatible_select (a b : Bool) :
    (observation a).Compatible (observation b) (select b) := by
  change (observation a).names.theoryHom ≫ (selectNames b).theoryHom =
    (observation b).names.theoryHom
  rw [← SignatureNames.theoryHom_comp]
  apply congrArg (fun n : SignatureNames observationSignature ambient => n.theoryHom)
  apply names_eq
  · rfl
  · rfl
  all_goals funext p
  all_goals exact PEmpty.elim p

/-- The syntactic compatibility generates the observation evaluation in the independent target. -/
theorem evaluation_select (a b : Bool) :
    (observation a).EvaluationCompatible (observation b) (select b) prescribed
      (DesignatedObservation.state_eq (compatible_select a b)) :=
  DesignatedObservation.evaluation_of_compatible (compatible_select a b) prescribed

/-- Take the actual pullback of the independent target along the interpretation selecting true. -/
def source : theory.fixedModels prescribed :=
  (ClosedFixedTheory.pullback prescribed (select true)).obj target

/-- Construction 7.5 observation test. Transport false through the pullback carrier equality to
distinguish the designated read from the other Boolean read. -/
def sourceState : source.model.obj.carrier ((observation false).names.onSort ObservationSort.state) :=
  cast (ClosedFixedTheory.pullbackObj_carrier prescribed (select true) target false).symm false

/-- The genuine source-to-pullback state arrow forces the designated source readout to be true. -/
theorem source_read_true :
    (observation false).read source sourceState = true := by
  have equation := DesignatedObservation.read_fixedHom_of_evaluation (evaluation_select false true)
    (show FixedModel.Hom source source from 𝟙 source) sourceState
  rw [read_target] at equation
  exact equation.symm

/-- The same state arrow fails the literal sixth equation with the wrong designated target name. -/
theorem wrong_target_readout (x : Bool) :
    (observation false).read target x ≠ (observation false).read source sourceState := by
  rw [read_target, source_read_true]
  intro same
  cases same

/-- The wrong designation fails Setting 7.1's semantic evaluation even on the actual target. -/
theorem wrong_target_not_evaluation
    (state : Theory.sortMap (ClosedFixedTheory.Hom.theoryHom (select true)) false = false) :
    ¬ (observation false).EvaluationCompatible (observation false) (select true) prescribed state := by
  intro evaluates
  have equation := DesignatedObservation.read_fixedHom_of_evaluation evaluates
    (show FixedModel.Hom source source from 𝟙 source) sourceState
  exact wrong_target_readout _ equation

/-- Keeping the fixed result sort does not make the wrong designated name compatible. -/
theorem wrong_target_not_compatible :
    ¬ (observation false).Compatible (observation false) (select true) := by
  intro compatible
  have equation := DesignatedObservation.read_fixedHom compatible
    (show FixedModel.Hom source source from 𝟙 source) sourceState
  exact wrong_target_readout _ equation

end SHIGURE.SemanticChanges.NativeSetFixedTheory.ObservationExamples
