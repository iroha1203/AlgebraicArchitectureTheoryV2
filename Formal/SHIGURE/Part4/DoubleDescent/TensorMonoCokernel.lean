import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoSections
import Formal.SHIGURE.Part2.Schemes.FppfEpimorphisms

/-!
# The quotient criterion for tensor Laws on an fppf cover

In Theorem 10.3 the local quotient is formed after pulling back the
domain map. The canonical cokernel comparison identifies the resulting
test map with the pullback of a single global morphism.
-/

noncomputable section
namespace SHIGURE.TensorMono
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
universe u v
variable {X Y : Scheme.{u}} {L M N : X.Modules}

/-- Theorem 10.3, quotient comparison API. The left adjoint on module
sheaves preserves the cokernel along any scheme map. Its canonical
isomorphism transports the test map for the domain of a partial operation. -/
theorem pullback_comp_π (f : Y ⟶ X) (i : L ⟶ M) (j : N ⟶ M) :
    (Scheme.Modules.pullback f).map (i ≫ cokernel.π j) ≫
      (PreservesCokernel.iso (Scheme.Modules.pullback f) j).hom =
    (Scheme.Modules.pullback f).map i ≫ cokernel.π ((Scheme.Modules.pullback f).map j) := by
  rw [Functor.map_comp, Category.assoc, PreservesCokernel.π_iso_hom]

/-- Theorem 10.3, quotient test on one chart. Cancelling the comparison
requires neither flatness of the chart nor injectivity of the domain map. -/
theorem pullback_quotient_iff (f : Y ⟶ X) (i : L ⟶ M) (j : N ⟶ M) :
    (Scheme.Modules.pullback f).map (i ≫ cokernel.π j) = 0 ↔
      (Scheme.Modules.pullback f).map i ≫ cokernel.π ((Scheme.Modules.pullback f).map j) = 0 := by
  rw [← cancel_mono (PreservesCokernel.iso (Scheme.Modules.pullback f) j).hom,
    pullback_comp_π, zero_comp]

/-- Theorem 10.3, coefficient descent for the quotient test. The
quasi-coherence assumptions of Setting 10.1 put both the source and the
actual sheaf cokernel in the faithful fppf comparison of Part II. -/
theorem quotient_iff (U : FppfCover.{u,v} X) (hL : IsQuasiCoherentModule L)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) (i : L ⟶ M) (j : N ⟶ M) :
    i ≫ cokernel.π j = 0 ↔ ∀ a, (Scheme.Modules.pullback (U.f a)).map i ≫
      cokernel.π ((Scheme.Modules.pullback (U.f a)).map j) = 0 := by
  constructor
  · intro h a
    rw [← pullback_quotient_iff, h, Functor.map_zero]
  · intro h
    apply RealizationFamilies.quasiCoherentMap_eq_of_fppf U hL
      (IsQuasiCoherentModule.cokernel j hN hM)
    intro a
    rw [Functor.map_zero, pullback_quotient_iff]
    exact h a

end SHIGURE.TensorMono
