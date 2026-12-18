import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorCone
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorNotHit
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorDoublingTest

/-! # Detection of actual failure by the cone in Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
namespace Test

/-- Since the product differential vanishes, the first component of a
primitive for the difference would solve (13.4) for the alternating
sequence of Proposition 13.7. -/
theorem not_hit (i : ℤ) :
    ¬ ∃ t, homologyMap (limitToTotal levels twice) i t =
      project _ i (alternatingPair i) := by
  apply second_required levels twice i _ (twice_zero (i-1))
  intro a h
  apply alternating_class_ne_zero
  apply (class_eq_zero_iff (doubling ℤ) alternating).mpr
  refine ⟨fun n => a n,?_⟩
  intro n
  have k : ((degreeTower levels twice (i-1)).phi a) n =
      (alternatingPair i).val.2 n := congrFun h n
  exact k

/-- This comparison is not a quasi-isomorphism. -/
theorem not_quasi : ¬ QuasiIso (limitToTotal levels twice) := by
  intro h
  have sur := (ConcreteCategory.isIso_iff_bijective
    (homologyMap (limitToTotal levels twice) 0)).mp inferInstance
  exact not_hit 0 (sur.2 _)

/-- In particular the cone has a nonzero cohomology object. -/
theorem cone_nonzero : ∃ i, ¬ CategoryTheory.Limits.IsZero
    ((CochainComplex.mappingCone (limitToTotal levels twice)).homology i) :=
  not_forall.mp (fun h => not_quasi ((cone_iff _).mpr h))

end Test

end SHIGURE.Milnor
