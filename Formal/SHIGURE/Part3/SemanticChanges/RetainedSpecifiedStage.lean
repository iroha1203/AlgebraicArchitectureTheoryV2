import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientNestedSupport
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientSupportStages
import Formal.SHIGURE.Part3.SemanticChanges.RetainedSupportSquare

/-! # Context restriction at subsequent supported tensor coefficient stages -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) {U V : A.ContextFamily}
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (V.val i)).total (V.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)
  {S T : CommAlgCat.{u} k}

local notation "support[" W "," tree "," d "]" =>
  originallyAdmitted A W names (@kept) tree (@keptRelations) (@keptPartials) R raw d

/-- Theorem 7.6, interchange at a further coefficient stage. Both context
families retain the translation witnesses of Construction 7.5. The original
raw diagram determines support independently of the current admissible datum. -/
theorem originalSupportedNestedContext_stage_eq (a : U ≤ V) (data : AdmissibleDiagrams S K)
    (c : S ⟶ T) :
    originalSupportedNestedContext A a names (@kept) (@treesU) (@treesV) (@keptRelations)
        (@keptPartials) R raw data.obj ⋙
      supportedNativeCoefficientChange A U names (@kept) (@treesU) (@keptRelations)
        (@keptPartials) R raw data c =
    supportedNativeCoefficientChange A V names (@kept) (@treesV) (@keptRelations)
        (@keptPartials) R raw data c ⋙
      originalSupportedNestedContext A a names (@kept) (@treesU) (@treesV) (@keptRelations)
        (@keptPartials) R raw ((admissibleDataChange c).obj data).obj := by
  let target := ((admissibleDataChange c).obj data).obj
  exact supportRestriction_square (support[V, (@treesV), data.obj])
    (support[U, (@treesU), data.obj]) (support[V, (@treesV), target]) (support[U, (@treesU), target])
    (FixedRetained.nestedContextRestriction A a names (@kept) (@treesU) (@treesV)
      (@keptRelations) (@keptPartials) S data.obj)
    (FixedRetained.nativeTotalCoefficientChange A U names (@kept) (@treesU)
      (@keptRelations) (@keptPartials) S data c)
    (FixedRetained.nativeTotalCoefficientChange A V names (@kept) (@treesV)
      (@keptRelations) (@keptPartials) S data c)
    (FixedRetained.nestedContextRestriction A a names (@kept) (@treesU) (@treesV)
      (@keptRelations) (@keptPartials) T target)
    (originalSupportedNestedContext A a names (@kept) (@treesU) (@treesV) (@keptRelations)
      (@keptPartials) R raw data.obj)
    (supportedNativeCoefficientChange A U names (@kept) (@treesU) (@keptRelations)
      (@keptPartials) R raw data c)
    (supportedNativeCoefficientChange A V names (@kept) (@treesV) (@keptRelations)
      (@keptPartials) R raw data c)
    (originalSupportedNestedContext A a names (@kept) (@treesU) (@treesV) (@keptRelations)
      (@keptPartials) R raw target)
    rfl rfl rfl rfl
    (FixedRetained.nestedContextCoefficientSquare A a names (@kept) (@treesU)
      (@treesV) (@keptRelations) (@keptPartials) S data c)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
