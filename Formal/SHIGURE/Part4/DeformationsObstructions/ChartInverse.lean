import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Inverse determinants of the fixed linear parts in Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
namespace Chart
variable {k : Type u} [CommRing k] {A : Type v} [AddCommGroup A] [Module k A]
  [Module.Free k A] [Module.Finite k A]
  {C : Type w} [AddCommGroup C] [Module k C] [Module.Free k C] [Module.Finite k C]

/-- Reindex the chosen target basis using the equality of the two
finite ranks, without changing it to a transported source basis. -/
def targetBasis (ρ : A ≃ₗ[k] C) :
    Module.Basis (Fin (Module.finrank k A)) k C :=
  (basis k C).reindex (finCongr ρ.finrank_eq.symm)

/-- The actual determinant in the two chosen systems of coordinates. -/
def determinant (ρ : A ≃ₗ[k] C) : k :=
  (LinearMap.toMatrix (basis k A) (targetBasis ρ) ρ.toLinearMap).det

/-- The prescribed inverse determinant uses the reverse edge equivalence. -/
def inverse (ρ : A ≃ₗ[k] C) : k :=
  (LinearMap.toMatrix (targetBasis ρ) (basis k A) ρ.symm.toLinearMap).det

/-- Consequently the inverse-determinant equation is already satisfied
over k. It requires no localization of the fixed coefficient ring. -/
theorem determinant_inverse (ρ : A ≃ₗ[k] C) :
    determinant ρ * inverse ρ = 1 := by
  have e : ρ.toLinearMap.comp ρ.symm.toLinearMap = LinearMap.id := by
    ext x
    exact ρ.apply_symm_apply x
  rw [determinant,inverse,← Matrix.det_mul,← LinearMap.toMatrix_comp,e,
    LinearMap.toMatrix_id,Matrix.det_one]

/-- In particular restricting the coefficients to an arbitrary algebra
preserves the chosen inverse, also over a zero ring. -/
theorem mapped_inverse (ρ : A ≃ₗ[k] C) (B : Type t) [CommRing B] [Algebra k B] :
    algebraMap k B (determinant ρ) * algebraMap k B (inverse ρ) = 1 := by
  rw [← map_mul,determinant_inverse,map_one]

end Chart

end SHIGURE.AffineReduction
