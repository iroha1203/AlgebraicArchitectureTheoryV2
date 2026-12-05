import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryPullback
import Formal.SHIGURE.Part1.NameOnlyBasicExamples

/-! # Independent fixed zero and mutable ambient one

The actual Bool model has zero=false and one=true. A permitted self-map keeps
zero while sending one to zero. Sending zero to one instead fails the quotient
triangle, even though the sort map is unchanged.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.ClosedFixedTheoryBasicExamples

open CategoryTheory

/-- Equality of the five actual name functions determines the typed-name record. -/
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

/-- The original fixed inclusion contains the complete nullary-zero declaration. -/
def fixedNames : Subsignature NameOnlyBasicExamples.fixedSignature NameOnlyBasicExamples.ambientSignature :=
  ⟨NameOnlyBasicExamples.names false, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b _; cases a; cases b; rfl
    · intro a b _; cases a; cases b; rfl
    · intro a; exact PEmpty.elim a
    · intro a; exact PEmpty.elim a
    · intro a; exact PEmpty.elim a⟩

/-- The actual ambient theory with its closed fixed vocabulary. -/
def fixedTheory : ClosedFixedTheory NameOnlyBasicExamples.fixedSignature :=
  ⟨NameOnlyBasicExamples.ambientSignature.emptyTheory, fixedNames⟩

/-- The original independent Bool model has the prescribed complete fixed reduct. -/
def originalModel : fixedTheory.fixedModels NameOnlyBasicExamples.fixedData :=
  ⟨NameOnlyBasicExamples.ambientModel,
    ((NameOnlyBasicExamples.names false).toInterpretation_pullback_obj_restrict NameOnlyBasicExamples.ambientModel).symm.trans
      NameOnlyBasicExamples.positive_pullback⟩

/-- Preserve zero and send the independently mutable one to either named value. -/
def ambientNames (b : Bool) : SignatureNames NameOnlyBasicExamples.ambientSignature NameOnlyBasicExamples.ambientSignature where
  onSort := id
  onTotal f := Bool.rec false b f
  onRel := PEmpty.elim
  onPartial := PEmpty.elim
  onQuantity := PEmpty.elim
  totalArity _ := rfl
  relInputs := fun x => PEmpty.elim x
  partialArity := fun x => PEmpty.elim x
  quantityArity := fun x => PEmpty.elim x

/-- The fixed inclusion commutes as actual names, including all primitive families. -/
private theorem good_names_comp (b : Bool) :
    (ambientNames b).comp (NameOnlyBasicExamples.names false) = NameOnlyBasicExamples.names false := by
  apply names_eq
  · rfl
  · funext x; cases x; rfl
  · funext x; exact PEmpty.elim x
  · funext x; exact PEmpty.elim x
  · funext x; exact PEmpty.elim x

/-- The preserved fixed data gives a triangle in the actual quotient theory category. -/
theorem good_triangle (b : Bool) :
    fixedNames.val.ambientHom ≫ (ambientNames b).theoryHom = fixedNames.val.ambientHom := by
  change (NameOnlyBasicExamples.names false).theoryHom ≫ (ambientNames b).theoryHom = (NameOnlyBasicExamples.names false).theoryHom
  rw [← SignatureNames.theoryHom_comp, good_names_comp]

/-- A permitted quotient morphism can change a primitive outside the fixed vocabulary. -/
def good (b : Bool) : ClosedFixedTheory.Hom fixedTheory fixedTheory :=
  ClosedFixedTheory.Hom.mk (ambientNames b).theoryHom (good_triangle b)

/-- A sort-preserving name map that sends the fixed zero to the distinct ambient one. -/
def badNames : SignatureNames NameOnlyBasicExamples.ambientSignature NameOnlyBasicExamples.ambientSignature where
  onSort := id
  onTotal _ := true
  onRel := PEmpty.elim
  onPartial := PEmpty.elim
  onQuantity := PEmpty.elim
  totalArity _ := rfl
  relInputs := fun x => PEmpty.elim x
  partialArity := fun x => PEmpty.elim x
  quantityArity := fun x => PEmpty.elim x

/-- The bad composite selects exactly the independent true constant. -/
private theorem bad_names_comp : badNames.comp (NameOnlyBasicExamples.names false) = NameOnlyBasicExamples.names true := by
  apply names_eq
  · rfl
  · funext x; cases x; rfl
  · funext x; exact PEmpty.elim x
  · funext x; exact PEmpty.elim x
  · funext x; exact PEmpty.elim x

/-- The independent actual primitive values refute the bad quotient triangle. -/
theorem bad_triangle :
    ¬(fixedNames.val.ambientHom ≫ badNames.theoryHom = fixedNames.val.ambientHom) := by
  intro h
  change (NameOnlyBasicExamples.names false).theoryHom ≫ badNames.theoryHom = (NameOnlyBasicExamples.names false).theoryHom at h
  rw [← SignatureNames.theoryHom_comp, bad_names_comp] at h
  apply NameOnlyBasicExamples.negative_pullback
  exact (congrArg (fun f : NameOnlyBasicExamples.fixedSignature.emptyTheory ⟶ NameOnlyBasicExamples.ambientSignature.emptyTheory =>
    ((Theory.modelPullback f).obj NameOnlyBasicExamples.ambientModel).obj) h).trans NameOnlyBasicExamples.positive_pullback

/-- The bad interpretation really does retain the original sort map. -/
theorem bad_sortMap : Theory.sortMap badNames.theoryHom = id := rfl

/-- Independent ambient data with both nullary primitive values false. -/
def changedStructure : Structure NameOnlyBasicExamples.ambientSignature where
  carrier _ := Bool
  total _ _ := false
  relation := fun x => PEmpty.elim x
  partialDomain := fun x => PEmpty.elim x
  partialValue := fun x => PEmpty.elim x
  quantity := fun x => PEmpty.elim x

/-- The generated fixed-model pullback of the original independent model. -/
def changedModel : fixedTheory.fixedModels NameOnlyBasicExamples.fixedData :=
  (ClosedFixedTheory.pullback NameOnlyBasicExamples.fixedData (good false)).obj originalModel

/-- The generic actual pullback recovers the independently written changed structure. -/
theorem changedModel_obj : changedModel.model.obj = changedStructure := by
  change ((Theory.modelPullback (ambientNames false).theoryHom).obj
    NameOnlyBasicExamples.ambientModel).obj = _
  erw [SignatureNames.ambientHom_pullback_obj_restrict]
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext b xs; cases b <;> rfl
  · funext r; exact PEmpty.elim r
  · funext p; exact PEmpty.elim p
  · exact Function.hfunext (by rfl) (fun p _ _ => PEmpty.elim p)
  · funext q; exact PEmpty.elim q

/-- The whole prescribed fixed reduct is generated by the quotient triangle. -/
theorem changedModel_fixed : fixedNames.val.restrict changedModel.model.obj =
    NameOnlyBasicExamples.fixedData :=
  ClosedFixedTheory.pullback_obj_reduct NameOnlyBasicExamples.fixedData (good false) originalModel

/-- Both actual pulled-back constants are false, retaining zero while changing one. -/
theorem changedModel_total (b : Bool) : changedModel.model.obj.total b Assignment.empty = false := by
  have h : HEq changedModel.model.obj.total changedStructure.total := by rw [changedModel_obj]
  rw [eq_of_heq h]
  rfl

/-- The independent original ambient one really was true. -/
theorem originalModel_one : originalModel.model.obj.total true Assignment.empty = true := rfl

end SHIGURE.SemanticChanges.ClosedFixedTheoryBasicExamples
