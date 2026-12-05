import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonFunctor
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedMapExtensionality

/-! # The actual mixed comparison functor is faithful

Theorem 7.6 comparison-arrow uniqueness follows from complete original
endpoint readout. Equality in the actual comma category identifies both
whole endpoint maps, which determine every original mixed arrow.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Comparison-functor API: equality of the two original semantic squares recovers the entire actual mixed arrow. -/
theorem comparisonFunctor_map_injective (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} {g h : FixedModel.Hom C C'}
    (same : (comparisonFunctor f D).map g = (comparisonFunctor f D).map h) : g = h := by
  apply mixedMap_ext f D
  · exact congrArg (fun m : (comparisonFunctor f D).obj C ⟶ (comparisonFunctor f D).obj C' => m.left) same
  · exact congrArg (fun m : (comparisonFunctor f D).obj C ⟶ (comparisonFunctor f D).obj C' => m.right) same

/-- Theorem 7.6 comparison-arrow uniqueness as the actual functor's Faithful instance. -/
instance comparisonFunctorFaithful (f : P ⟶ Q) (D : Structure K) : (comparisonFunctor f D).Faithful where
  map_injective := comparisonFunctor_map_injective f D

/-- Complete-arrow API: equality is reflected and preserved by the original semantic comparison functor. -/
theorem comparisonFunctor_map_eq_iff (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} (g h : FixedModel.Hom C C') :
    (comparisonFunctor f D).map g = (comparisonFunctor f D).map h ↔ g = h :=
  ⟨comparisonFunctor_map_injective f D, fun same => congrArg (comparisonFunctor f D).map same⟩

end SHIGURE.SemanticChanges.LiteralMixed
