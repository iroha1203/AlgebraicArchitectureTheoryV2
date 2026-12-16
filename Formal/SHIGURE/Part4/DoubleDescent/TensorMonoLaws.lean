import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoReflection
import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoCokernel

/-! # Local tests for relations and domains in Theorem 10.3 -/

noncomputable section
namespace SHIGURE.TensorMono
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
universe u v
variable {X : Scheme.{u}} {L M N : X.Modules}
    (U : FppfCover.{u,v} X) (hL : IsQuasiCoherentModule L)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)

/-- Each local test is a test in the usual subobject lattice on that chart. -/
def localSubobject (hL : IsQuasiCoherentModule L) (hM : IsQuasiCoherentModule M)
    (i : L ⟶ M) [Mono i] (a : U.I₀) :
    Subobject ((Scheme.Modules.pullback (U.f a)).obj M) := by
  haveI := (mono_iff U hL hM i).mp inferInstance a
  exact Subobject.mk ((Scheme.Modules.pullback (U.f a)).map i)

include hL hM hN in
/-- A map factors through a domain exactly when every chart map factors
through the pulled-back domain. The local factors need no extra hypothesis. -/
theorem factor_iff_cover (i : L ⟶ M) (j : N ⟶ M) [Mono j] :
    (∃ d, d ≫ j = i) ↔ ∀ a, ∃ d, d ≫ (Scheme.Modules.pullback (U.f a)).map j =
      (Scheme.Modules.pullback (U.f a)).map i := by
  rw [factor_iff, quotient_iff U hL hM hN]
  apply forall_congr'
  intro a
  haveI := (mono_iff U hN hM j).mp inferInstance a
  exact (factor_iff _ _).symm

/-- The inclusion Law in the tensor mode of Setting 10.1. -/
theorem subobject_iff_cover (i : L ⟶ M) (j : N ⟶ M) [Mono i] [Mono j] :
    Subobject.mk i ≤ Subobject.mk j ↔
      ∀ a, localSubobject U hL hM i a ≤ localSubobject U hN hM j a := by
  rw [subobject_iff, quotient_iff U hL hM hN]
  apply forall_congr'
  intro a
  haveI := (mono_iff U hL hM i).mp inferInstance a
  haveI := (mono_iff U hN hM j).mp inferInstance a
  exact (subobject_iff ((Scheme.Modules.pullback (U.f a)).map i)
    ((Scheme.Modules.pullback (U.f a)).map j)).symm

variable (opens : Scheme.OpenCover.{v} X)

include hM hN in
/-- Monicity is also detected by the original open restrictions. -/
theorem zariski_mono (j : N ⟶ M) :
    Mono j ↔ ∀ a, Mono ((Scheme.Modules.pullback (opens.f a)).map j) :=
  mono_iff (effectiveOpenCoverAsFppf opens) hN hM j

/-- The inclusion test on an open cover uses the same two original domains. -/
theorem zariski_subobject (i : L ⟶ M) (j : N ⟶ M) [Mono i] [Mono j] :
    Subobject.mk i ≤ Subobject.mk j ↔
      ∀ a, localSubobject (effectiveOpenCoverAsFppf opens) hL hM i a ≤
        localSubobject (effectiveOpenCoverAsFppf opens) hN hM j a :=
  subobject_iff_cover (effectiveOpenCoverAsFppf opens) hL hM hN i j

end SHIGURE.TensorMono
