import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedSemanticSquare
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointFunctors
import Mathlib.CategoryTheory.Comma.Basic

/-! # The actual comparison functor from all mixed fixed models

Theorem 7.6 sends every actual mixed object to its independent endpoints
and original quotient-valued state arrow. Every actual mixed arrow supplies
the two original fixed endpoint maps and their proved semantic square.
This is an actual functor into mathlib's comma category, with all identities
and compositions retained.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- The actual comma object retains both original whole endpoints and the original state FixedHom. -/
def comparisonCommaObject (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    Comma (𝟭 (P.fixedModels D)) (ClosedFixedTheory.pullback D f) :=
  ⟨readSource f D C, readTarget f D C, comparisonStateHom f D C⟩

/-- Comma-object source API: no independently given source data is replaced. -/
theorem comparisonCommaObject_left (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (comparisonCommaObject f D C).left = readSource f D C := rfl

/-- Comma-object target API: the original independent target fixed model is retained. -/
theorem comparisonCommaObject_right (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (comparisonCommaObject f D C).right = readTarget f D C := rfl

/-- Comma-object arrow API: the entire original quotient-valued state arrow is retained. -/
theorem comparisonCommaObject_hom (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (comparisonCommaObject f D C).hom = comparisonStateHom f D C := rfl

/-- Theorem 7.6: every actual mixed fixed-model arrow maps to the original semantic comma square. -/
def comparisonFunctor (f : P ⟶ Q) (D : Structure K) :
    ComparisonFixedModel f D ⥤ Comma (𝟭 (P.fixedModels D)) (ClosedFixedTheory.pullback D f) where
  obj := comparisonCommaObject f D
  map g := {
    left := readSourceMap f D g
    right := readTargetMap f D g
    w := comparisonStateHom_square f D g }
  map_id C := by
    apply Comma.hom_ext
    · exact readSourceMap_id f D C
    · exact readTargetMap_id f D C
  map_comp g h := by
    apply Comma.hom_ext
    · exact readSourceMap_comp f D g h
    · exact readTargetMap_comp f D g h

/-- Comparison-functor object API exposes the full original comma object. -/
theorem comparisonFunctor_obj (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (comparisonFunctor f D).obj C = comparisonCommaObject f D C := rfl

/-- Comparison-functor source-map API retains the whole original source endpoint arrow. -/
theorem comparisonFunctor_map_left (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') : ((comparisonFunctor f D).map g).left = readSourceMap f D g := rfl

/-- Comparison-functor target-map API independently retains the whole original target endpoint arrow. -/
theorem comparisonFunctor_map_right (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') : ((comparisonFunctor f D).map g).right = readTargetMap f D g := rfl

end SHIGURE.SemanticChanges.LiteralMixed
