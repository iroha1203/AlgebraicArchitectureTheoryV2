import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedPrimitiveMaps
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveMapExamples

/-! # Fixed copying maps in the two-sort model

A collapse of states preserves the shared value carrier. A collapse of values violates fixedness.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.CopyingTheory
open AlgebraicGeometry CategoryTheory SHIGURE.Copying

namespace FixedExamples
open CopyingPrimitiveExamples

/-- The actual fixed vocabulary contains the value carrier once and no variable primitives. -/
def valueSignature : Signature.{0} where
  SortType := PUnit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity e := nomatch e
  relInputs e := nomatch e
  partialArity e := nomatch e
  quantityArity e := nomatch e

/-- Include the single shared value carrier in the original two-sort vocabulary. -/
def valueNames : Subsignature valueSignature PrimitiveComparisonExamples.signature :=
  ⟨{ onSort := fun _ => true
     onTotal := fun e => nomatch e
     onRel := fun e => nomatch e
     onPartial := fun e => nomatch e
     onQuantity := fun e => nomatch e
     totalArity := fun e => nomatch e
     relInputs := fun e => nomatch e
     partialArity := fun e => nomatch e
     quantityArity := fun e => nomatch e },
    ⟨(fun (a b : PUnit) _ => by cases a; cases b; rfl),
      (fun (a _b : Empty) _ => Empty.elim a),
      (fun (a _b : Empty) _ => Empty.elim a),
      (fun (a _b : Empty) _ => Empty.elim a),
      (fun (a _b : Empty) _ => Empty.elim a)⟩⟩

/-- Equality of the shared carrier fixes this complete carrier-only reduct. -/
private theorem value_reduct_ext
    {J : GrothendieckTopology (Over base)} (D E : SheafStructure valueSignature J)
    (h : D.carrier = E.carrier) : D = E := by
  cases D with
  | mk dc dt dr dd dp dq =>
    cases E with
    | mk ec et er ed ep eq =>
      cases h
      have ht : dt = et := funext fun e => nomatch e
      cases ht
      have hr : dr = er := funext fun e => nomatch e
      cases hr
      have hd : dd = ed := funext fun e => nomatch e
      cases hd
      have hp : dp = ep := funext fun e => nomatch e
      cases hp
      have hq : dq = eq := funext fun e => nomatch e
      cases hq
      rfl

/-- The fixed data is a native sheaf structure, not a selected isomorphism class. -/
def valueData := restrictDeclarations valueNames.val (endpoint false false).obj

/-- The independently chosen source has exactly the same shared primitive reduct. -/
def fixedSource :
    FixedCopyingModel (S := PrimitiveComparisonExamples.theory) valueNames valueData :=
  ⟨endpoint true true, value_reduct_ext _ _ rfl⟩

/-- Identity pullback retains the target's literal shared reduct. -/
private theorem target_fixed :
    restrictDeclarations valueNames.val
      ((pullback (Interpretation.identity PrimitiveComparisonExamples.theory) base).obj
        (endpoint false false)).obj = valueData := by
  rw [identityTarget]
  rfl

/-- The noninjective raw comparison fixes the original entire value sheaf. -/
private def fixedPositive :
    FixedPrimitiveModelMap (Interpretation.identity PrimitiveComparisonExamples.theory)
      valueNames valueData fixedSource (endpoint false false) target_fixed :=
  ⟨positive, by
    intro s
    change positive.val true = _
    rw [positive_fixes_value]
    rfl⟩

/-- An actual fixed native arrow may collapse state sections while fixing
its literal shared value carrier. -/
theorem fixed_copying_positive_noninjective :
    let f := fixedPrimitiveHomEquiv
      (Interpretation.identity PrimitiveComparisonExamples.theory)
      valueNames valueData fixedSource (endpoint false false) target_fixed fixedPositive
    (FixedCopyingModel.Hom.modelHom f).hom.onSort true = 𝟙 _ ∧
      ¬ Function.Injective
        (((FixedCopyingModel.Hom.modelHom f).hom.onSort false).val.app
          (Opposite.op (Over.mk (𝟙 base)))) := by
  change positive.val true = 𝟙 _ ∧
    ¬ Function.Injective ((positive.val false).val.app (Opposite.op (Over.mk (𝟙 base))))
  exact ⟨positive_fixes_value, positive_state_not_injective⟩

/-- Collapsing only values is still a lawful native map: domains depend only on state. -/
private def valueCollapse :
    StructureMap (PrimitiveComparisonExamples.realization false false)
      (PrimitiveComparisonExamples.realization false false) where
  onSort := fun (s : Bool) => match s with
    | false => id
    | true => fun _ => false
  total_comm _ _ := rfl
  relation_mem _ _ held := held
  partial_mem _ _ held := held
  partial_comm _ _ := rfl
  quantity_comm _ _ := rfl

/-- The original target has exactly the same literal prescribed value reduct. -/
def valueEndpoint :
    FixedCopyingModel (S := PrimitiveComparisonExamples.theory) valueNames valueData :=
  ⟨endpoint false false, rfl⟩

/-- This is an actual native sheaf model arrow before imposing the shared identity condition. -/
private def valueCollapseHom : valueEndpoint.model ⟶ valueEndpoint.model :=
  ObjectProperty.homMk (constantStructureMap base valueCollapse)

/-- A lawful whole native arrow can violate the fixed carrier condition:
its action on the actual constant true section changes the prescribed value. -/
theorem lawful_value_collapse_not_fixed :
    ¬ FixedCopyingModel.FixesCarriers valueEndpoint valueEndpoint valueCollapseHom := by
  letI : Nonempty base := inferInstanceAs (Nonempty (PrimeSpectrum ℤ))
  intro fixed
  have h := fixed PUnit.unit
  change constantCarrierMap base (fun _ : Bool => false) = 𝟙 (constantCarrier base Bool) at h
  have q := congrArg
    (fun z : constantCarrier base Bool ⟶ constantCarrier base Bool =>
      z.val.app (Opposite.op (Over.mk (𝟙 base)))
        (nativeState base (Over.mk (𝟙 base)) true)) h
  change nativeState base (Over.mk (𝟙 base)) false =
    nativeState base (Over.mk (𝟙 base)) true at q
  have bad := congrArg
    (fun a : LocallyConstant base Bool => a (Classical.choice inferInstance)) q
  change false = true at bad
  cases bad

end FixedExamples
end SHIGURE.SemanticChanges.CopyingTheory
