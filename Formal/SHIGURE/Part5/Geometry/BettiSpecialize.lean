import Formal.SHIGURE.Part5.Geometry.BettiFinrank
import Formal.SHIGURE.Part5.Geometry.BettiRank
import Formal.SHIGURE.Part5.Geometry.ScalarFlat
import Mathlib.RingTheory.TensorProduct.Free

/-!
# 補題D.4　剰余体上の三項への特殊化

## Implementation notes

複体の微分を基底で行列にし、各項のテンソル積基底で係数の像を取る。
剰余体への写像は平坦とは限らないため、特殊化した複体のコホモロジーを
そこで直接計算する。
-/

open Module CategoryTheory
open scoped SHIGURE.Diagnostic.Input
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {R K : Type u} [CommRing R] [Field K]
  {I J L : Type*} [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J]

/-- 補題D.4 の剰余体上の複体の次元。三項の有限基底以外の次数に制約はない。 -/
theorem finrank_eq_value (D : CochainComplex (ModuleCat.{u} K) ℤ)
    (e : Basis I K (D.X 0)) (f : Basis J K (D.X 1)) (g : Basis L K (D.X 2))
    (A : Matrix J I R) (B : Matrix L J R) (φ : R →+* K)
    (hA : LinearMap.toMatrix e f (D.d 0 1).hom = A.map φ)
    (hB : LinearMap.toMatrix f g (D.d 1 2).hom = B.map φ) :
    finrank K (D.homology 1) = value A B φ := by
  letI : FiniteDimensional K (D.X 1) := Module.Finite.of_basis f
  have h := finrank_homology D
  rw [value, map_block, rank_block, ← hA, ← hB, Matrix.rank_eq_finrank_range_toLin _ f e,
    Matrix.rank_eq_finrank_range_toLin _ g f, Matrix.toLin_toMatrix, Matrix.toLin_toMatrix,
    ← finrank_eq_card_basis f]
  omega

/-- 補題D.4 の各自由加群の基底を体上に移す。 -/
def tensorBasis {I : Type*} {M : ModuleCat.{u} R} (φ : R →+* K) (e : Basis I R M) :
    Basis I K ((ModuleCat.extendScalars φ).obj M) :=
  letI := φ.toAlgebra
  Algebra.TensorProduct.basis K e

omit [DecidableEq J] in
/-- 補題D.4 の各微分の行列の成分は係数の像である。 -/
theorem tensorBasis_matrix {M N : ModuleCat.{u} R} (φ : R →+* K)
    (e : Basis I R M) (f : Basis J R N) (d : M ⟶ N) :
    LinearMap.toMatrix (tensorBasis φ e) (tensorBasis φ f)
      ((ModuleCat.extendScalars φ).map d).hom = (LinearMap.toMatrix e f d.hom).map φ := by
  letI := φ.toAlgebra
  exact LinearMap.toMatrix_baseChange K d.hom e f

/-- 補題D.4 の局所代表の茎を剰余体に移す場合の次元。微分の行列は
元の基底で計算し、平坦性を仮定せずに各成分を体に写す。 -/
theorem finrank_tensor (D : CochainComplex (ModuleCat.{u} R) ℤ)
    (e : Basis I R (D.X 0)) (f : Basis J R (D.X 1)) (g : Basis L R (D.X 2))
    (φ : R →+* K) :
    finrank K ((((ModuleCat.extendScalars φ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj D).homology 1) =
      value (LinearMap.toMatrix e f (D.d 0 1).hom) (LinearMap.toMatrix f g (D.d 1 2).hom) φ := by
  exact finrank_eq_value
    (((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj D)
    (tensorBasis φ e) (tensorBasis φ f) (tensorBasis φ g) _ _ φ
    (tensorBasis_matrix φ e f (D.d 0 1)) (tensorBasis_matrix φ f g (D.d 1 2))

end SHIGURE.Diagnostic.Betti
