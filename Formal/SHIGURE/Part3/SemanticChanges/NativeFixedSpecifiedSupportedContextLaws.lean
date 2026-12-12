import Formal.SHIGURE.Part3.SemanticChanges.OriginalSupportReflection
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedSpecifiedNestedContextLaws
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientNestedSupport

/-! # Supported context restrictions and coefficient images in Theorem 7.6

All equations are on the original supported full subcategories. The support
is computed before completion, even for a nonflat coefficient change.
-/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization FixedRetained

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) {U V W : A.ContextFamily}
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (V.val i)).total (V.val l).total)
  (treesW : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (W.val i)).total (W.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)

variable {S : CommAlgCat.{u} k} (data : TensorDomainStructure.Diagrams S K)

local notation "support[" C "," tree "," datum "]" =>
  originallyAdmitted A C names (@kept) tree (@keptRelations) (@keptPartials) R raw datum
local notation "restrict[" a "," left "," right "," datum "]" =>
  originalSupportedNestedContext A a names (@kept) left right (@keptRelations) (@keptPartials) R raw datum
local notation "native[" a "," left "," right "," B "," datum "]" =>
  nestedContextRestriction A a names (@kept) left right (@keptRelations) (@keptPartials) B datum

/-- Theorem 7.6. Repeating the original context is the identity after
restricting the target to objects with original admission. -/
theorem originalSupportedNestedContext_id :
    restrict[le_refl U, (@treesU), (@treesU), data] = 𝟭 _ := by
  apply supportFunctor_ext (support[U, (@treesU), data])
  change (support[U, (@treesU), data]).ι ⋙ native[le_refl U, (@treesU), (@treesU), S, data] =
    (support[U, (@treesU), data]).ι
  rw [nestedContextRestriction_id, Functor.comp_id]

/-- Theorem 7.6. Successive original inclusions compose on the entire
supported target after any number of coefficient changes. -/
theorem originalSupportedNestedContext_comp (a : U ≤ V) (b : V ≤ W) :
    restrict[b, (@treesV), (@treesW), data] ⋙ restrict[a, (@treesU), (@treesV), data] =
      restrict[a.trans b, (@treesU), (@treesW), data] := by
  apply supportFunctor_ext (support[U, (@treesU), data])
  change (support[W, (@treesW), data]).ι ⋙
      (native[b, (@treesV), (@treesW), S, data] ⋙ native[a, (@treesU), (@treesV), S, data]) =
    (support[W, (@treesW), data]).ι ⋙ native[a.trans b, (@treesU), (@treesW), S, data]
  rw [nestedContextRestriction_comp]

/-- Theorem 7.6. The two mixed routes agree as actual functors with target
the full supported coefficient image of the smaller context. -/
theorem originalSupportedNestedCoefficient_eq (a : U ≤ V) (b : R ⟶ S) :
    native[a, (@treesU), (@treesV), R, raw] ⋙
        originalSupportedCoefficientChange A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R raw b =
      originalSupportedCoefficientChange A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) R raw b ⋙
        restrict[a, (@treesU), (@treesV), (coefficientImage R b raw)] := by
  apply supportFunctor_ext (support[U, (@treesU), (coefficientImage R b raw)])
  exact originalCoefficient_nested A a names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R raw b

/-- Theorem 7.6. The actual supported mixed comparison already used by
the simplex comparison is precisely the equality of the two original routes. -/
theorem originalSupportedNestedCoefficient_eqToIso (a : U ≤ V) (b : R ⟶ S) :
    originalSupportedNestedCoefficient A a names (@kept) (@treesU) (@treesV) (@keptRelations)
        (@keptPartials) R raw b =
      eqToIso (originalSupportedNestedCoefficient_eq A names (@kept) (@treesU) (@treesV)
        (@keptRelations) (@keptPartials) R raw a b) :=
  preimage_eqToIso (support[U, (@treesU), (coefficientImage R b raw)])
    (originalSupportedNestedCoefficient_eq A names (@kept) (@treesU) (@treesV)
      (@keptRelations) (@keptPartials) R raw a b)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
