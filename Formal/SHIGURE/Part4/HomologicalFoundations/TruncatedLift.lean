import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedFace
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Polynomial representatives of normalized one-forms (C.1)

The projection in degree one subtracts the degeneracy of the second face.
It commutes with taking a differential. Its polynomial values have zero
augmentation, so the Leibniz rule on the augmentation ideal allows us to
lift scalar multiples as well as sums of projected basis elements.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory Simplicial Algebra.Extension PolynomialResolution
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- Additivity of the base-changed differential used to assemble the C.1 lift. -/
private theorem lift_form_add (x y : stage A 2) :
    form A 1 (x + y) = form A 1 x + form A 1 y := by
  unfold form
  rw [map_add, TensorProduct.tmul_add]

/-- Subtracting the degenerate part of a polynomial in C.1 subtracts its form. -/
theorem form_sub (x y : stage A 2) :
    form A 1 (x - y) = form A 1 x - form A 1 y := by
  unfold form
  rw [map_sub, TensorProduct.tmul_sub]

/-- On the kernel of the second face, multiplication by a lift of a scalar
acts on forms by that scalar. In C.1 the augmentation factors through this
face, so the linearity of `kerToTensor` applies. -/
private theorem lift_form_smul (a : A) (y : stage A 2)
    (hy : polyFace A (1 : Fin 2) y = 0) :
    form A 1 (sectionAt A 2 a * y) = a • form A 1 y := by
  let P := presentation A 1
  have hε : algebraMap P.Ring A y = 0 := by
    change pull A (empty 2) y = 0
    refine (DFunLike.congr_fun
      (pull_empty A (SimplexCategory.δ (1 : Fin 2)).toOrderHom) y).symm.trans ?_
    exact (congrArg (pull A (empty 1)) hy).trans (map_zero _)
  let z : P.ker := ⟨y, RingHom.mem_ker.mpr hε⟩
  let f := KaehlerDifferential.kerToTensor k P.Ring A
  have h := f.map_smul (P.σ a) z
  rw [← algebraMap_smul A (P.σ a) (f z), P.algebraMap_σ] at h
  exact h

/-- Implementation notes. Apply the degree-one normalization operator of C.1
on all forms, since individual basis vectors need not be normalized. -/
private def projectOne : (presentation A 1).CotangentSpace →ₗ[A]
    (presentation A 1).CotangentSpace :=
  LinearMap.id - ((forms A).σ (0 : Fin 1)).hom.comp ((forms A).δ (1 : Fin 2)).hom

/-- For an exact form, the simplicial identity d₁s₀ = id provides a
polynomial representative of its projection with vanishing second face. -/
private theorem project_form_lift (x : stage A 2) :
    ∃ y : stage A 2, polyFace A (1 : Fin 2) y = 0 ∧
      form A 1 y = projectOne A (form A 1 x) := by
  let s : stage A 1 →ₐ[k] stage A 2 := pull A (SimplexCategory.σ (0 : Fin 1)).toOrderHom
  let z := polyFace A (1 : Fin 2) x
  refine ⟨x - s z, ?_, ?_⟩
  · have hs : polyFace A (1 : Fin 2) (s z) = z :=
      ConcreteCategory.congr_hom ((polynomial A).δ_comp_σ_succ (i := (0 : Fin 1))) z
    rw [map_sub, hs]
    exact sub_self z
  · rw [form_sub]
    have hs : (forms A).σ (0 : Fin 1) ((forms A).δ (1 : Fin 2) (form A 1 x)) =
        form A 1 (s z) := by
      rw [face_form]
      exact operator_form A (m := 1) (n := 0) (SimplexCategory.σ (0 : Fin 1)).toOrderHom z
    exact congrArg (fun t : (presentation A 1).CotangentSpace => form A 1 x - t) hs.symm

/-- The projected differentials of the polynomial generators span the
normalized term in C.1. The lift is closed under sums and scalar multiples. -/
private theorem project_one_lift (v : (presentation A 1).CotangentSpace) :
    ∃ y : stage A 2, polyFace A (1 : Fin 2) y = 0 ∧ form A 1 y = projectOne A v := by
  have hv := (generators A 1).cotangentSpaceBasis.mem_span v
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [basis_eq]
    exact project_form_lift A _
  | zero =>
    exact ⟨0, map_zero _, (form_zero A 1).trans (map_zero (projectOne A)).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp, ep⟩ := hx
    obtain ⟨q, hq, eq⟩ := hy
    refine ⟨p + q, ?_, ?_⟩
    · rw [map_add, hp, hq, add_zero]
    · rw [lift_form_add, ep, eq, map_add]
  | smul a x _ hx =>
    obtain ⟨p, hp, ep⟩ := hx
    refine ⟨sectionAt A 2 a * p, ?_, ?_⟩
    · rw [map_mul, hp, mul_zero]
    · rw [lift_form_smul A a p hp, ep, map_smul]

/-- Every degree-one chain of the full cotangent complex in C.1 is
represented by the differential of a polynomial with zero second face. -/
theorem normalized_form_lift (w : (full A).X 1) :
    ∃ y : stage A 2, polyFace A (1 : Fin 2) y = 0 ∧ form A 1 y = incl (forms A) 1 w := by
  let v := incl (forms A) 1 w
  have hv : ((forms A).δ (1 : Fin 2)).hom v = 0 :=
    (incl_range (forms A) 0 v).mp ⟨w, rfl⟩ 0
  obtain ⟨y, hy, ey⟩ := project_one_lift A v
  refine ⟨y, hy, ey.trans ?_⟩
  change v - ((forms A).σ (0 : Fin 1)).hom (((forms A).δ (1 : Fin 2)).hom v) = v
  rw [hv, map_zero, sub_zero]

end SHIGURE.Cotangent
