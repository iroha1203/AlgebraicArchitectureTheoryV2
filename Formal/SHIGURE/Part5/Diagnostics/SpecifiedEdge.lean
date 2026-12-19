import Formal.SHIGURE.Part5.Diagnostics.SpecifiedBase
import Formal.SHIGURE.Part5.Diagnostics.ThreeMap

/-!
# 例16.21　一本の辺と係数準同型

## Implementation notes

頂点 0,1 を順に積の左右に置く。微分を右から左を引く向きに固定し、係数の加法準同型を両頂点と辺で使う。
-/

open CategoryTheory CategoryTheory.Limits CochainComplex
noncomputable section
namespace SHIGURE.Diagnostic.Specified
namespace Edge
variable (A B : Type) [AddCommGroup A] [AddCommGroup B]

/-- 例16.21 の一本の辺の微分。 -/
def diff : (A × A) →ₗ[ℤ] A := LinearMap.snd _ _ _ - LinearMap.fst _ _ _

/-- 例16.21 の微分は右の頂点の値から左の値を引く。 -/
theorem diff_apply (p : A × A) : diff A p = p.2 - p.1 := rfl

/-- 例16.21 の両端点と一本の辺を持つ三項。 -/
def short : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (diff A)) (0 : _ ⟶ ModuleCat.of ℤ PUnit.{1}) Limits.comp_zero

/-- 例16.21 の零延長。 -/
def complex := Three.complex (short A)

/-- 例16.21 の頂点差の式。 -/
theorem d_zero (p : A × A) : (complex A).d 0 1 p = p.2 - p.1 := by
  exact ConcreteCategory.congr_hom (Three.d_zero (short A)) p

variable {A B} (f : A →ₗ[ℤ] B)

/-- 例16.21 の同じ係数変換を両端と辺に施す。 -/
def changeCoeff : short A ⟶ short B where
  τ₁ := ModuleCat.ofHom (f.prodMap f)
  τ₂ := ModuleCat.ofHom f
  τ₃ := 0
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (map_sub f x.2 x.1).symm
  comm₂₃ := by
    change _ ≫ (0 : _ ⟶ _) = _ ≫ (0 : _ ⟶ _)
    rw [comp_zero,comp_zero]

/-- 例16.21 の実際の比較。 -/
def compare : complex A ⟶ complex B := Three.map (changeCoeff f)

/-- 例16.21 の比較の頂点座標。 -/
theorem compare_zero (p : A × A) : (compare f).f 0 p = (f p.1,f p.2) := rfl

/-- 例16.21 の比較の辺座標。 -/
theorem compare_one (x : A) : (compare f).f 1 x = f x := rfl

/-- 例16.21 で定数対の指定は不一致零と適合する。 -/
theorem compatible (t : B) : (complex B).d 0 1 (t,t) = (compare f).f 1 0 := by
  rw [d_zero,sub_self,map_zero]

end Edge

end SHIGURE.Diagnostic.Specified
