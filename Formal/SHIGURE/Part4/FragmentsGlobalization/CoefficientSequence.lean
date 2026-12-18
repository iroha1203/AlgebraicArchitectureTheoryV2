import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientComplex

/-! # The sequence of complexes from the coefficient cover -/

noncomputable section
namespace SHIGURE.Coefficient
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Protocol
open Alternating

/-- Restricting one source gives zero difference in both occupied degrees. -/
theorem composite : changeMap diagonal ≫ changeMap gap = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (changeMap gap).f i ((changeMap diagonal).f i x) = 0
  by_cases hi : i = 0
  · subst i
    apply (Pair.source (diff (away 6))).injective
    rw [source_map,source_map,map_zero]
    exact exact_product.apply_apply_eq_zero _
  by_cases hj : i = 1
  · subst i
    apply (Pair.target (diff (away 6))).injective
    rw [target_map,target_map,map_zero]
    exact exact_product.apply_apply_eq_zero _
  haveI := outside (away 6) hi hj
  exact Subsingleton.elim _ _

/-- Pairs of sequences in the middle term are written as sequences of pairs. -/
def sequence : ShortComplex (CochainComplex (ModuleCat ℤ) ℤ) :=
  ShortComplex.mk (changeMap diagonal) (changeMap gap) composite

/-- The sequence in a single integer degree. -/
abbrev term (i : ℤ) := sequence.map (eval _ _ i)

end SHIGURE.Coefficient
