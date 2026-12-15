import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinRows
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismExamples

/-! # Nonzero kernel and nonzero image on the same augmented row (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open CategoryTheory AlgebraicTopology PolynomialResolution
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

variable [Nontrivial A]

/-- Identified labels give a nonzero boundary, while a single generator
in the same module is outside the image of the differential. -/
theorem row_separates [Nontrivial k] (j : ℕ) :
    let b := boundary A (labelFace f (j+1)) 0
    (∃ y, b y ≠ 0) ∧ ¬ Function.Surjective b := by
  obtain ⟨x, z, he, hx⟩ := Function.not_injective_iff.mp (label_collision f j 0).2
  let u : labels f (j+1) 0 →₀ A := Finsupp.single x 1
  let v : labels f (j+1) 0 →₀ A := Finsupp.single z 1
  have hu : push A (labelAug f (j+1) 0) (u-v) = 0 := by
    rw [map_sub, push_single, push_single, he, sub_self]
  obtain ⟨y, hy⟩ := (row_exact_zero f (j+1) _).mp hu
  refine ⟨⟨y, ?_⟩, ?_⟩
  · rw [hy, sub_ne_zero]
    intro h
    have hc := DFunLike.congr_fun h x
    simp [u, v, hx] at hc
  · intro h
    have hc := (row_exact_zero f (j+1) u).mpr (h u)
    rw [push_single, Finsupp.single_eq_zero] at hc
    exact one_ne_zero hc

end SHIGURE.Transitivity.Prism
