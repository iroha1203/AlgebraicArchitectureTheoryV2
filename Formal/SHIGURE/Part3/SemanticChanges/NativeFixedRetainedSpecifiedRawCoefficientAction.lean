import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCompletionRows
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientTotals

/-! # Coefficient action on the original raw specified total category -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  {R S : CommAlgCat.{u} k} (b : R ⟶ S) (raw : TensorDomainStructure.Diagrams R K)

/-- The actual native coefficient image of all original raw endpoints and arrows,
regarded as fixed over the coefficient image of the auxiliary completion. -/
def originalCoefficientChange :
    FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw ⥤
      FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
        S (coefficientImage R b raw) := by
  let D : AdmissibleDiagrams R K := complete R raw
  let source : FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw ⥤
      FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R D.obj :=
    originalToCompletedTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw
  let target : FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R D.obj ⥤
      FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
        S ((admissibleDataChange b).obj D).obj :=
    FixedRetained.nativeTotalCoefficientChange A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R D b
  exact source ⋙ target

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
