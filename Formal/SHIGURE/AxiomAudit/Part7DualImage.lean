import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part7.MinimalRealizationHankel.IntegerObservationImage

/-! # Kernel audit for the integer dual observation after Lemma 23.8 -/

namespace SHIGURE.AxiomAudit.Part7DualImage

open MinimalRing MinimalRing.IntegerExample
open scoped TensorProduct

/-- The same rank-one system has an injective observation, even dual
coordinates, and zero observation after changing scalars to the two-element field. -/
theorem check_integer_observation :
    Function.Injective (boundedObservationMap system observation () 0) ∧
    ¬ Function.Surjective (boundedObservationMap system observation () 0).dualMap ∧
    (LinearMap.range (boundedObservationMap system observation () 0).dualMap).map
        (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).toLinearMap = Ideal.span {(2 : ℤ)} ∧
    (LinearMap.range (allWordDualObservationMap system observation ())).map
        (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).toLinearMap = Ideal.span {(2 : ℤ)} ∧
    boundedObservationMap (E := fun _ => ZMod 2 ⊗[ℤ] ℤ)
      (I := fun _ => ZMod 2 ⊗[ℤ] ℤ) (O := fun _ => ZMod 2 ⊗[ℤ] ℤ)
      (baseChangeSystem (ZMod 2) system) (fun u => (observation u).baseChange (ZMod 2)) () 0 = 0 :=
  ⟨boundedObservation_injective, boundedObservation_dualMap_not_surjective,
    integer_dualObservation_image.1, integer_dualObservation_image.2,
    boundedObservation_baseChange_zmod_two⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.MinimalRing.IntegerExample.mem_twice_dualMap_range,
  SHIGURE.MinimalRing.IntegerExample.boundedObservation_dualMap_range,
  SHIGURE.MinimalRing.IntegerExample.boundedObservation_range_test,
  SHIGURE.MinimalRing.IntegerExample.allWordDualObservation_range,
  SHIGURE.MinimalRing.IntegerExample.twice_dualMap_image,
  SHIGURE.MinimalRing.IntegerExample.integer_dualObservation_image
]

end SHIGURE.AxiomAudit.Part7DualImage

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part7DualImage
