import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveDual
import Mathlib.LinearAlgebra.LeftExact

/-!
# Derivations in the dual of (C.1)

Implementation notes. The conormal sequence presents the Kähler differentials of the quotient.
Applying Hom into an arbitrary coefficient module computes the kernel in
degree zero of Lemma C.1.
-/

noncomputable section
namespace SHIGURE.Conormal
open Algebra Algebra.Extension

universe u
variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  (P : Extension.{u} k A) (M : Type u) [AddCommGroup M] [Module A M]

/-- A functional annihilates the conormal differential precisely when it
factors through the projection to the differentials of A over k. -/
theorem ker_dual :
    LinearMap.ker (dual P M) = LinearMap.range (P.toKaehler.lcomp A M) :=
  LinearMap.exact_iff.mp (LinearMap.exact_lcomp_of_exact_of_surjective M
    P.exact_cotangentComplex_toKaehler P.toKaehler_surjective)

/-- Surjectivity of the projection makes the factorization unique. -/
def kernelEquivKaehler :
    LinearMap.ker (dual P M) ≃ₗ[A] (KaehlerDifferential k A →ₗ[A] M) :=
  (LinearEquiv.ofEq _ _ (ker_dual P M)).trans
    (LinearEquiv.ofInjective (P.toKaehler.lcomp A M)
      (LinearMap.lcomp_injective_of_surjective P.toKaehler P.toKaehler_surjective)).symm

variable [Module k M] [IsScalarTower k A M]

/-- The degree-zero kernel in Lemma C.1 represents k-derivations into M,
where k acts on M through A. -/
def kernelEquiv : LinearMap.ker (dual P M) ≃ₗ[A] Derivation k A M :=
  (kernelEquivKaehler P M).trans (KaehlerDifferential.linearMapEquivDerivation k A)

/-- The inverse sends a derivation to the pullback of its universal factorization. -/
theorem kernelEquiv_symm_apply (D : Derivation k A M) :
    ((kernelEquiv P M).symm D).val = D.liftKaehlerDifferential.comp P.toKaehler :=
  rfl

/-- Evaluation of the pullback on a pure tensor of a differential. -/
theorem kernelEquiv_symm_tmul_D (D : Derivation k A M) (a : A) (x : P.Ring) :
    ((kernelEquiv P M).symm D).val
        (TensorProduct.tmul P.Ring a (KaehlerDifferential.D k P.Ring x)) =
      a • D (algebraMap P.Ring A x) := by
  rw [kernelEquiv_symm_apply, LinearMap.comp_apply, toKaehler,
    KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D,
    map_smul, Derivation.liftKaehlerDifferential_comp_D]

/-- The descended derivation can be evaluated using any representative in P. -/
theorem kernelEquiv_apply_algebraMap (f : LinearMap.ker (dual P M)) (x : P.Ring) :
    kernelEquiv P M f (algebraMap P.Ring A x) =
      f.val (TensorProduct.tmul P.Ring (1 : A) (KaehlerDifferential.D k P.Ring x)) := by
  have h := kernelEquiv_symm_tmul_D P M (kernelEquiv P M f) 1 x
  rw [LinearEquiv.symm_apply_apply, one_smul] at h
  exact h.symm

variable {P} {Q : Extension.{u} k A}

/-- Precomposition by the chain map of Lemma C.1 preserves the degree-zero kernel. -/
def pullKernel (f : P.Hom Q) :
    LinearMap.ker (dual Q M) →ₗ[A] LinearMap.ker (dual P M) :=
  ((CotangentSpace.map f).lcomp A M).restrict (by
    intro h hh
    rw [LinearMap.mem_ker] at hh ⊢
    apply LinearMap.ext
    intro x
    change h (CotangentSpace.map f (P.cotangentComplex x)) = 0
    rw [CotangentSpace.map_cotangentComplex]
    exact DFunLike.congr_fun hh (Cotangent.map f x))

/-- Changing presentation leaves the descended derivation unchanged. -/
theorem kernelEquiv_natural (f : P.Hom Q) (h : LinearMap.ker (dual Q M)) :
    kernelEquiv P M (pullKernel M f h) = kernelEquiv Q M h := by
  ext a
  obtain ⟨x, rfl⟩ := P.algebraMap_surjective a
  rw [kernelEquiv_apply_algebraMap]
  change h.val (CotangentSpace.map f _) = _
  rw [CotangentSpace.map_tmul, map_one, ← kernelEquiv_apply_algebraMap,
    Hom.toAlgHom_apply, f.algebraMap_toRingHom]
  rfl

end SHIGURE.Conormal
