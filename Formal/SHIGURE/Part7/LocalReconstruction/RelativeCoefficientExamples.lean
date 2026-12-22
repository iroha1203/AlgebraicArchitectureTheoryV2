import Formal.SHIGURE.Part3.ConstrainedChanges.RuleWordMeaningExamples
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeCoefficientTables

/-! # Integer comparisons for coefficient transport in Setting 22.4

## Implementation notes

Use the action of Chapter 8 on the groupoid of admissible records. Every
integer gives the same category and transport functor, so those two blocks
alone omit the degree. Reading the comparison graphs at the admissible
nullary record distinguishes the actions. Mixing two degrees tests the
triangle in Cat after restriction to the admissible groupoid.
-/

namespace SHIGURE.Reconstruction.Relative.Examples

open CategoryTheory ConstrainedChanges ConstrainedChanges.Examples.IntegerWords

/-- The degree-one unit of Definition 8.1 and its inverse compositor
pass all three coefficient tests of Setting 22.4 in Cat. -/
theorem twisted_coefficients_valid :
    let M := semanticRuleFamily (records twist)
    CoefficientFields.Valid (X := fun a : Base => M.obj ⟨a⟩)
      (fun _ _ f => M.map f.toLoc)
      (fun a => M.mapId ⟨a⟩, fun _ _ _ f g => M.mapComp f.toLoc g.toLoc) :=
  CoefficientFields.valid_read (semanticRuleFamily (records twist))

/-- The zero-degree compositor violates the left triangle of Setting 22.4
at the admissible nullary record when the unit has degree one. -/
theorem mismatched_coefficients_not_valid :
    let M := semanticRuleFamily (records twist)
    let N := semanticRuleFamily (records 1)
    ¬ CoefficientFields.Valid (X := fun a : Base => M.obj ⟨a⟩)
      (fun _ _ f => M.map f.toLoc)
      (fun a => M.mapId ⟨a⟩, fun _ _ _ f g => N.mapComp f.toLoc g.toLoc) := by
  intro M N bad
  have h := bad.left (𝟙 (Discrete.mk ()))
  have e := CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans h)
    (⟨SingleObj.star Label, trivial⟩ : AdmissibleGroupoid rule (allowed ⟨()⟩))
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg InducedCategory.Hom.hom e)

/-- The two comparison graphs of Setting 22.4 recover both integer labels
at the admissible record, in opposite orders for the unit and compositor. -/
theorem coefficient_comparison_entries (s : Label) :
    let a := Discrete.mk ()
    let t := (CoefficientFields.tables Base).assemble.symm (semanticRuleFamily (records s))
    let pair := fun (i j : Label) (x : AdmissibleGroupoid rule (allowed a)) =>
      ((⟨i⟩, ⟨j⟩) : (x ⟶ x) × (x ⟶ x))
    HEq (fun x => ((t.2.2.val.1 a).entries.value x).val) (pair s s⁻¹) ∧
      HEq (fun x => ((t.2.2.val.2 a a a (𝟙 a) (𝟙 a)).entries.value x).val) (pair s⁻¹ s) := by
  intro a t pair
  let M := (CoefficientFields.tables Base).assemble t
  let N := semanticRuleFamily (records s)
  have h : M = N := Equiv.apply_symm_apply _ _
  let f := (𝟙 a).toLoc
  change HEq (fun x => ((M.mapId ⟨a⟩).hom.toNatTrans.app x,
      (M.mapId ⟨a⟩).inv.toNatTrans.app x)) (pair s s⁻¹) ∧
    HEq (fun x => ((M.mapComp f f).hom.toNatTrans.app x,
      (M.mapComp f f).inv.toNatTrans.app x)) (pair s⁻¹ s)
  rw [h]
  refine ⟨HEq.rfl, ?_⟩
  change HEq (pair s⁻¹ (s⁻¹)⁻¹) (pair s⁻¹ s)
  rw [inv_inv]

/-- Even with the same categories and transport functors the coefficient
tables of Setting 22.4 distinguish all degrees of the unit. -/
theorem coefficient_tables_detect_degree (s r : Label) :
    let F := fun z : Label => semanticRuleFamily (records z)
    let t := (CoefficientFields.tables.{0,0,0,0} Base).assemble.symm
    (F s).toPrefunctor = (F r).toPrefunctor ∧ (t (F s) = t (F r) ↔ s = r) := by
  intro F t
  refine ⟨rfl, ⟨?_, fun h => congrArg (fun z => t (F z)) h⟩⟩
  intro h
  have e := t.injective h
  let a := Discrete.mk ()
  let x : AdmissibleGroupoid rule (allowed a) := ⟨SingleObj.star Label, trivial⟩
  have u : HEq ((F s).mapId ⟨a⟩).hom.toNatTrans.app
      ((F r).mapId ⟨a⟩).hom.toNatTrans.app := by rw [e]
  exact congrArg InducedCategory.Hom.hom (congrFun (eq_of_heq u) x)

end SHIGURE.Reconstruction.Relative.Examples
