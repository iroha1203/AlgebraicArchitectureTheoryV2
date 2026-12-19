import Formal.SHIGURE.Part5.Arithmetic.MetricBound
import Formal.SHIGURE.Part5.Diagnostics.ThreeMap

/-!
# 例C.8　二項整数複体

## Implementation notes

二例に共通の二項複体を三項複体の零延長で構成する。一般の整数行列を入力とし、選んだ標準基底でその行列が復元できることを確かめる。
-/

open CategoryTheory Module Matrix
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic Lattice
namespace Two
variable {p q : ℕ} (A : Matrix (Fin q) (Fin p) ℤ)

/-- 例C.8 の微分と零写像を持つ短複体。 -/
def row : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom A.mulVecLin)
    (0 : ModuleCat.of ℤ (Fin q → ℤ) ⟶ ModuleCat.of ℤ (Fin 0 → ℤ)) (by simp)

/-- 例C.8 の二項複体。 -/
abbrev complex := Three.complex (row A)

/-- 例C.8 の二項複体の範囲外は零。 -/
theorem outside (n : ℤ) (h : n < 0 ∨ 1 < n) : Subsingleton ((complex A).X n) := by
  by_cases e : n = 2
  · subst n
    exact inferInstanceAs (Subsingleton (Fin 0 → ℤ))
  exact ModuleCat.subsingleton_of_isZero
    (Three.isZero_X _ n (by omega) (by omega) e)

/-- 例C.8 の各次数の基底数。 -/
def width (p q : ℕ) : ℤ → ℕ
  | 0 => p
  | 1 => q
  | _ => 0

/-- 例C.8 の指定整数基底。 -/
def basis : ∀ n : ℤ, Basis (Fin (width p q n)) ℤ ((complex A).X n)
  | 0 => Pi.basisFun ℤ (Fin p)
  | 1 => Pi.basisFun ℤ (Fin q)
  | .ofNat (r+2) => by
    haveI := outside A ((r+2 : ℕ) : ℤ) (by omega)
    exact Basis.empty (ι := Fin 0) _
  | .negSucc r => by
    haveI := outside A (.negSucc r) (by omega)
    exact Basis.empty (ι := Fin 0) _

/-- 例C.8 の指定整数基底による標準内積。 -/
abbrev metric := Metric.standard (complex A) (fun n => Fin (width p q n)) (basis A)

/-- 例C.8 で実微分に使う基底の正規直交性。 -/
theorem orthonormal (n : ℤ) :
    Orthonormal ℝ (fun l => embed (complex A) n ((metric A).coord n) ((metric A).basis n l)) :=
  Metric.standard_orthonormal _ _ _ _

/-- 例C.8 の指定整数基底で復元した微分行列は A。 -/
theorem differential_eq :
    differential (complex A) 1 (basis A 0) (basis A 1) = A := by
  ext i j
  rw [differential_apply]
  change ((complex A).d 0 1).hom (Pi.basisFun ℤ (Fin p) j) i = _
  rw [Three.d_zero]
  change (A *ᵥ Pi.basisFun ℤ (Fin p) j) i = _
  simp [Pi.basisFun_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

end Two

end SHIGURE.IntegerRegulator
