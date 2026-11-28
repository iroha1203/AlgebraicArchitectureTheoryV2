import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Surjectivity after an arbitrary local change of coefficients

This is the ring-theoretic input to the arbitrary pullback statement for
the minimal locus in Lemma 23.8 and Theorem 6.12.  The target is finite;
the local change of coefficients need not be flat.  Nakayama's lemma
is applied to the finite cokernel, after passage to the extension of
residue fields induced by the local ring homomorphism.
-/

namespace SHIGURE.MinimalScheme

open TensorProduct
open scoped TensorProduct

section Local

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- API for Lemma 23.8: an arbitrary local change of coefficients detects
vanishing of finite modules.  Finiteness is used only by Nakayama over `R`;
faithful flatness is used only for the induced extension of residue fields. -/
theorem subsingleton_lTensor_local_iff [Module.Finite R N] :
    Subsingleton (S ⊗[R] N) ↔ Subsingleton N := by
  constructor
  · intro h
    letI := h
    let k := IsLocalRing.ResidueField R
    let l := IsLocalRing.ResidueField S
    have hSN : Subsingleton (l ⊗[S] (S ⊗[R] N)) := inferInstance
    have hlN : Subsingleton (l ⊗[R] N) :=
      (AlgebraTensorModule.cancelBaseChange R S l l N).toEquiv.subsingleton_congr.mp hSN
    have hlkN : Subsingleton (l ⊗[k] (k ⊗[R] N)) :=
      (AlgebraTensorModule.cancelBaseChange R k l l N).toEquiv.subsingleton_congr.mpr hlN
    have hkN : Subsingleton (k ⊗[R] N) :=
      (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right k l).mp hlkN
    exact (IsLocalRing.subsingleton_tensorProduct (R := R)).mp hkN
  · intro h
    letI := h
    infer_instance

/-- API for the arbitrary base change of the minimal locus (Lemma 23.8):
a map with finite target is surjective exactly when its scalar extension
along a local ring homomorphism is surjective.  No flatness hypothesis is
imposed on `S` over `R`. -/
theorem surjective_lTensor_local_iff [Module.Finite R N] (f : M →ₗ[R] N) :
    Function.Surjective (f.lTensor S) ↔ Function.Surjective f := by
  constructor
  · intro h
    let Q := N ⧸ LinearMap.range f
    haveI : Module.Finite R Q := Module.Finite.quotient R (LinearMap.range f)
    have htop : LinearMap.range (f.lTensor S) = ⊤ := LinearMap.range_eq_top.mpr h
    have hquot : Subsingleton ((S ⊗[R] N) ⧸ LinearMap.range (f.lTensor S)) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    let e := lTensor.equiv S f.exact_map_mkQ_range
      (Submodule.mkQ_surjective (LinearMap.range f))
    have hSQ : Subsingleton (S ⊗[R] Q) := e.toEquiv.subsingleton_congr.mp hquot
    have hQ : Subsingleton Q := (subsingleton_lTensor_local_iff (S := S)).mp hSQ
    exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hQ)
  · exact LinearMap.lTensor_surjective S

end Local

section Tower

variable {R A B M N : Type*} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- API for coefficient towers in the minimal-locus proof: cancelling
successive scalar extensions preserves surjectivity of the actual map. -/
theorem surjective_baseChange_baseChange_iff (f : M →ₗ[R] N) :
    Function.Surjective ((f.baseChange A).baseChange B) ↔
      Function.Surjective (f.baseChange B) := by
  rw [LinearMap.baseChange_baseChange]
  change Function.Surjective
      ((AlgebraTensorModule.cancelBaseChange R A B B N).symm.toLinearMap ∘ₗ
        f.baseChange B ∘ₗ (AlgebraTensorModule.cancelBaseChange R A B B M).toLinearMap) ↔
      Function.Surjective (f.baseChange B)
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h ((AlgebraTensorModule.cancelBaseChange R A B B N).symm y)
    exact ⟨AlgebraTensorModule.cancelBaseChange R A B B M x,
      (AlgebraTensorModule.cancelBaseChange R A B B N).symm.injective hx⟩
  · intro h
    exact (AlgebraTensorModule.cancelBaseChange R A B B N).symm.surjective.comp
      (h.comp (AlgebraTensorModule.cancelBaseChange R A B B M).surjective)

variable [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]

/-- API for stalk comparisons in Lemma 23.8: in a coefficient tower whose
upper map is local, scalar extension to either of the two local rings
detects the same surjectivity for a map with finite target over the base.
Taking `A` and `B` to be the local rings at a point and its inverse image
provides the ring input for arbitrary pullback of the surjectivity locus. -/
theorem surjective_baseChange_local_tower_iff [Module.Finite R N] (f : M →ₗ[R] N) :
    Function.Surjective (f.baseChange B) ↔ Function.Surjective (f.baseChange A) := by
  have hlocal := surjective_lTensor_local_iff (S := B) (f.baseChange A)
  rw [← LinearMap.baseChange_eq_ltensor] at hlocal
  exact (surjective_baseChange_baseChange_iff (A := A) (B := B) f).symm.trans hlocal

end Tower

section AtPrime

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- API for affine charts in Theorem 6.12: after any coefficient change,
surjectivity at a prime is equivalent to surjectivity at its image prime.
The only finiteness hypothesis is on the original target module. -/
theorem surjective_baseChange_atPrime_iff [Module.Finite R N] (f : M →ₗ[R] N)
    (p : PrimeSpectrum R) (q : PrimeSpectrum S) [q.asIdeal.LiesOver p.asIdeal] :
    Function.Surjective ((f.baseChange S).baseChange (Localization.AtPrime q.asIdeal)) ↔
      Function.Surjective (f.baseChange (Localization.AtPrime p.asIdeal)) := by
  haveI : IsLocalHom (algebraMap (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime q.asIdeal)) :=
    Localization.isLocalHom_localRingHom p.asIdeal q.asIdeal (algebraMap R S)
      Ideal.LiesOver.over
  exact (surjective_baseChange_baseChange_iff (A := S)
    (B := Localization.AtPrime q.asIdeal) f).trans
      (surjective_baseChange_local_tower_iff (A := Localization.AtPrime p.asIdeal)
        (B := Localization.AtPrime q.asIdeal) f)

end AtPrime

end SHIGURE.MinimalScheme
