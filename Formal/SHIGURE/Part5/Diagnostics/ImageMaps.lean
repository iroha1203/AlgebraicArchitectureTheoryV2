import Formal.SHIGURE.Part5.Diagnostics.ImageCompatible
import Formal.SHIGURE.Part5.Diagnostics.ImageSurjective
import Formal.SHIGURE.Part5.Diagnostics.ImageCoefficients
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonComp

/-!
# 構成16.5　順像係数複体による分解

## Implementation notes

成分の総空間の複体を P とし、各次数の積表示には equiv0、equiv1、equiv2 を使う。命題16.2 の短複体の射から整数次数の射へ移す。
-/

open CategoryTheory HomologicalComplex
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 構成16.5 の有理順像係数複体。 -/
abbrev direct := (middle m hm).cochains ℚ

/-- 構成16.5 の粗セルの各値を定数として持ち上げる射。 -/
def eta : M.cochains ℚ ⟶ direct m hm :=
  Three.map ((project m hm).shortMap ℚ (project_compatible m hm))

/-- 構成16.5 の成分の値を細セルに戻す射。 -/
def eps : direct m hm ⟶ K.cochains ℚ :=
  Three.map ((factor m hm).shortMap ℚ (factor_compatible m hm))

/-- 構成16.5 の原始比較。命題16.2 で固定した一つの可視セル系にも使う。 -/
def original : M.cochains ℚ ⟶ K.cochains ℚ := Three.map (m.shortMap ℚ hm)

/-- 構成16.5 の原始比較の分解。二つのセル対応の合成を命題16.2 の合成則で双対化する。 -/
theorem decompose : original m hm = eta m hm ≫ eps m hm := by
  rw [original, eta, eps, ← Three.map_comp, ← CellMap.shortMap_thenMap]
  exact congrArg Three.map (Input.shortMap_congr ℚ (factor_project m hm).symm)

/-- 構成16.5 の頂点での定数関数。 -/
theorem eta_zero (x : M.V → ℚ) (v : Verts m hm) :
    (eta m hm).f 0 x v = x v.1 :=
  (project m hm).shortMap_τ₁_apply ℚ (project_compatible m hm) x v

/-- 構成16.5 の辺での定数関数。 -/
theorem eta_one (x : M.E → ℚ) (e : Links m hm) :
    (eta m hm).f 1 x e = x e.1 :=
  (project m hm).shortMap_τ₂_apply ℚ (project_compatible m hm) x e

/-- 構成16.5 の面での定数関数。 -/
theorem eta_two (x : M.F → ℚ) (f : Tiles m) :
    (eta m hm).f 2 x f = x f.1 :=
  (project m hm).shortMap_τ₃_apply ℚ (project_compatible m hm) x f

/-- 構成16.5 の細頂点での成分の評価。 -/
theorem eps_zero (x : Verts m hm → ℚ) (v : K.V) :
    (eps m hm).f 0 x v = x (mark m hm v) :=
  (factor m hm).shortMap_τ₁_apply ℚ (factor_compatible m hm) x v

/-- 構成16.5 の細辺での成分の評価。退化した辺では零。 -/
theorem eps_one (x : Links m hm → ℚ) (a : K.E) :
    (eps m hm).f 1 x a = ((sendEdge m hm a).map x).getD 0 :=
  (factor m hm).shortMap_τ₂_apply ℚ (factor_compatible m hm) x a

/-- 構成16.5 の細面での成分の評価。退化した面では零。 -/
theorem eps_two (x : Tiles m → ℚ) (f : K.F) :
    (eps m hm).f 2 x f = ((sendFace m f).map x).getD 0 :=
  (factor m hm).shortMap_τ₃_apply ℚ (factor_compatible m hm) x f

end SHIGURE.Diagnostic.Image
