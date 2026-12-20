import Formal.SHIGURE.Part5.Geometry.RootProductChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# 定理D.8・16.32　階数一のスペクトル診断と構成16.8

## Implementation notes

各読み出しの値を自由加群上の 1 × 1 行列に入れ、特性多項式を計算する。
幾何点で根の集合を比べるだけでは、読み出しの合流時に重複度が失われる。
そこで因子の族を構成16.8 の一次式の族と同定し、同じ積と整除の証明を用いて
根スキームの制限を含む層複体全体の一致を得る。この比較は個々のチャート上で
任意の正則読み出しに適用でき、フレーム変更による値の不変性を必要としない。
-/

open CategoryTheory AlgebraicGeometry Polynomial SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

variable {A A' : Type u} [CommRing A] [CommRing A'] {L S : Type u} (a : L → S → A)

/-- 付録D.5 末尾の階数一の因子。構成16.8 の係数環で各読み出しを作用させる。 -/
def scalarFactor (l : L) (s : S) : A[X] :=
  (Matrix.diagonal fun _ : Fin 1 => a l s).charpoly

/-- 定理D.8 の階数一の場合に用いる因子の同定。係数環が可換なら成立する。 -/
theorem scalarFactor_eq_linear : scalarFactor a = RootFamily.linear a := by
  funext l s
  rw [scalarFactor, Matrix.charpoly_diagonal, Fintype.prod_unique]
  rfl

variable [Finite S]

/-- 定理D.8 の係数変更に使う積の公式。構成16.8 の有限支持を保ち、
任意の係数準同型で読み出しの値を移す。 -/
theorem scalar_product_map (b : A →+* A') (l : L) (V : Set S) :
    (RootFamily.product (scalarFactor a) l V).map b =
      RootFamily.product (scalarFactor fun i s => b (a i s)) l V := by
  rw [scalarFactor_eq_linear, scalarFactor_eq_linear]
  exact RootFamily.linear_map b (fun _ _ => rfl) l V

open scoped Classical
attribute [local instance] Fintype.ofFinite

/-- 構成16.31 の積を係数変更して評価する公式。有限支持上で同じ値を取る
複数の Source も、構成16.8 と同じ回数だけ積に寄与する。 -/
theorem eval_map_scalar_product (b : A →+* A') (l : L) (V : Set S) (x : A') :
    ((RootFamily.product (scalarFactor a) l V).map b).eval x =
      ∏ s : V, (x - b (a l s)) := by
  rw [scalar_product_map, scalarFactor_eq_linear, RootFamily.product_linear, split_eq_prod]
  simp only [eval_prod, eval_sub, eval_X, eval_C]

/-- 定理16.32 の階数一の場合。体に値を取る点では、補題D.1 により
有限支持上の相異なる読み出しの値が根を尽くす。 -/
theorem values_scalar_product {Ω : Type u} [Field Ω] (b : A →+* Ω) (l : L) (V : Set S) :
    values (RootFamily.product (scalarFactor a) l V) b =
      Set.range (fun s : V => b (a l s)) := by
  rw [scalarFactor_eq_linear, RootFamily.product_linear, values_split]
  rfl

/-- 定理D.8・16.32 のスカラー読み出しの比較。構成16.8 の有限添字と面に沿う
支持の単調性のもと、任意のチャートの引き戻し上で微分も含めて複体が一致する。 -/
theorem complex_scalarFactor_eq_scalarComplex {B : Scheme.{u}} (t : B ⟶ Spec (.of A))
    (Λ : Type u) [Ring Λ] [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono) :
    RootFamily.complex t (RootFamily.product (scalarFactor a))
      (RootFamily.product_dvd (scalarFactor a)) Λ U h =
        RootFamily.scalarComplex t a Λ U h :=
  congrArg (fun p => RootFamily.complex t (RootFamily.product p)
    (RootFamily.product_dvd p) Λ U h) (scalarFactor_eq_linear a)

end SHIGURE.Diagnostic.Spectral
