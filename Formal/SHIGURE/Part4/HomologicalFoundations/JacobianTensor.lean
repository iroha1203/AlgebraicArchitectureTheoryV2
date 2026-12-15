import Mathlib.RingTheory.Smooth.Local
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Specialization of a relation at a point (C.2) -/

namespace SHIGURE.RationalPoint
open TensorProduct
variable {P K : Type*} [CommRing P] [CommRing K] [Algebra P K]
  (h : Function.Surjective (algebraMap P K))
include h

/-- Every tensor over a quotient algebra has a representative with
coefficient one, even for modules with no chosen generators. -/
theorem exists_one_tmul {M : Type*} [AddCommGroup M] [Module P M]
    (z : K ⊗[P] M) : ∃ x : M, (1 : K) ⊗ₜ[P] x = z := by
  induction z with
  | zero => exact ⟨0, by rw [tmul_zero]⟩
  | tmul a x =>
    obtain ⟨p, rfl⟩ := h a
    exact ⟨p • x, by rw [← smul_tmul, Algebra.smul_def, mul_one]⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, tmul_add ..⟩

/-- A representative dies after specialization exactly when it is in the
product of the ideal of the point with the ideal of relations. -/
theorem one_tmul_relation_zero {I : Ideal P} (x : I) :
    (1 : K) ⊗ₜ[P] x = 0 ↔ x.val ∈ RingHom.ker (algebraMap P K) * I := by
  let m := RingHom.ker (algebraMap P K)
  let e : (P ⧸ m) ≃ₐ[P] K :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId P K) h
  let E := TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl P I)
  have he : E ((1 : P ⧸ m) ⊗ₜ[P] x) = (1 : K) ⊗ₜ[P] x := by simp [E]
  rw [← he, map_eq_zero_iff _ E.injective]
  change x ∈ LinearMap.ker (TensorProduct.mk P (P ⧸ m) I 1) ↔ _
  rw [LinearMap.ker_tensorProductMk]
  have hm : Submodule.map I.subtype (m • (⊤ : Submodule P I)) = m * I := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top]
    rfl
  change _ ↔ I.subtype x ∈ m * I
  rw [← hm, Submodule.mem_map]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, heq⟩ => Subtype.ext heq ▸ hy⟩

end SHIGURE.RationalPoint
