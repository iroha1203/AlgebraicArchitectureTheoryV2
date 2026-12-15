import Mathlib.RingTheory.Extension.Cotangent.Basic

/-! # Differentials with fixed coefficients and varying base rings (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open TensorProduct KaehlerDifferential
open scoped TensorProduct

variable (k P A : Type*) [CommRing k] [CommRing P] [CommRing A] [Algebra k P] [Algebra P A]

/-- One-forms on P over k with values in a fixed algebra A. The map
from P to A need not be surjective. -/
abbrev Forms := A ⊗[P] Ω[P⁄k]

variable {k P} {l Q : Type*} [CommRing l] [CommRing Q] [Algebra l Q] [Algebra Q A]
  (g : k →+* l) (f : P →+* Q)
  (h : ∀ x, f (algebraMap k P x) = algebraMap l Q (g x))
  (ha : ∀ y, algebraMap Q A (f y) = algebraMap P A y)

/-- Functoriality for a square of ring maps compatible with the
augmentations to the fixed coefficient ring. -/
def onForms (h : ∀ x, f (algebraMap k P x) = algebraMap l Q (g x))
    (ha : ∀ y, algebraMap Q A (f y) = algebraMap P A y) :
    Forms k P A →ₗ[A] Forms l Q A := by
  letI := g.toAlgebra
  letI := f.toAlgebra
  letI := ((algebraMap l Q).comp g).toAlgebra
  letI : IsScalarTower k l Q := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower k P Q := IsScalarTower.of_algebraMap_eq (fun x => (h x).symm)
  letI : IsScalarTower P Q A := IsScalarTower.of_algebraMap_eq (fun x => (ha x).symm)
  apply LinearMap.liftBaseChange
  exact (TensorProduct.mk _ _ _ 1).restrictScalars _ ∘ₗ KaehlerDifferential.map k l P Q

/-- The induced map differentiates the image of each element. -/
theorem onForms_tmul (a : A) (y : P) :
    onForms A g f h ha (a ⊗ₜ D k P y) = a ⊗ₜ D l Q (f y) := by
  simp only [onForms, LinearMap.liftBaseChange_tmul, LinearMap.coe_comp,
    LinearMap.coe_restrictScalars, Function.comp_apply, map_D, mk_apply]
  rw [smul_tmul', smul_eq_mul, mul_one]
  rfl

/-- Pure tensors of exact differentials determine all linear maps. -/
theorem forms_ext {M : Type*} [AddCommGroup M] [Module A M]
    {u v : Forms k P A →ₗ[A] M}
    (he : ∀ (a : A) (y : P), u (a ⊗ₜ D k P y) = v (a ⊗ₜ D k P y)) : u = v := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add => simp only [map_add, *]
  | tmul a b =>
    obtain ⟨w, rfl⟩ := KaehlerDifferential.tensorProductTo_surjective _ _ b
    induction w with
    | zero => simp
    | add => simp only [map_add, tmul_add, *]
    | tmul => simp only [Derivation.tensorProductTo_tmul, tmul_smul, smul_tmul', he]

end SHIGURE.Transitivity
