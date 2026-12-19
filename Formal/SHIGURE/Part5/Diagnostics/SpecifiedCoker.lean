import Formal.SHIGURE.Part5.Diagnostics.SpecifiedEdge
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedTorsor
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedResidual

/-!
# 例16.21　一本の辺の零次コホモロジーと残差

## Implementation notes

両端の値が等しい閉元を左端で評価する。定理16.20 の `zeroEquiv` を経由すると
比較の誘導射と係数準同型が対応する。余核の抽象的な同型だけでは半整数の類を
特定できないので、mathlib の `ModuleCat.cokernelIsoRangeQuotient` と
`Submodule.Quotient.equiv` を合成し、標準射による像を計算する。
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section
namespace SHIGURE.Diagnostic.Specified.Edge

variable (A : Type) [AddCommGroup A]

/-- 例16.21 の閉元の同定。辺の微分が両端の差なので、左端の値から右端も復元できる。 -/
private def closedEquiv : LinearMap.ker ((complex A).d 0 1).hom ≃ₗ[ℤ] A where
  toFun x := x.val.1
  invFun t := ⟨(t,t), by rw [LinearMap.mem_ker, d_zero, sub_self]⟩
  left_inv x := by
    have hx : (complex A).d 0 1 x.val = 0 := x.property
    rw [d_zero, sub_eq_zero] at hx
    exact Subtype.ext (Prod.ext rfl hx.symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 例16.21 の零次コホモロジー。一本の辺の零延長では次数 −1 が零である。 -/
def hZeroEquiv : (complex A).homology 0 ≃ₗ[ℤ] A :=
  (zeroEquiv (complex A) (Three.isZero_X (short A) (-1) (by decide) (by decide)
    (by decide))).symm.trans (closedEquiv A)

/-- 例16.21 の `hZeroEquiv` の代表公式。一本の辺の閉元の左端を読む。 -/
theorem hZeroEquiv_classOf (x : LinearMap.ker ((complex A).d 0 1).hom) :
    hZeroEquiv A (classOf (complex A) 0 x) = x.val.1 := by
  rw [hZeroEquiv, LinearEquiv.trans_apply, ← zeroEquiv_apply (complex A)
    (Three.isZero_X (short A) (-1) (by decide) (by decide) (by decide)),
    LinearEquiv.symm_apply_apply]
  rfl

variable {A} {B : Type} [AddCommGroup B] (f : A →ₗ[ℤ] B)

/-- 例16.21 の零次比較。両端に同じ係数準同型を使うと、零次の誘導射はその準同型になる。 -/
theorem hZeroEquiv_homologyMap (x : (complex A).homology 0) :
    hZeroEquiv B (homologyMap (compare f) 0 x) = f (hZeroEquiv A x) := by
  obtain ⟨a,rfl⟩ := classOf_surjective (complex A) 0 x
  rw [homologyMap_classOf, hZeroEquiv_classOf, mapCocycle_val, compare_zero,
    hZeroEquiv_classOf]

/-- 例16.21 の `cokerEquiv` に使う像の同定。零次比較の公式と左端評価の全射性による。 -/
theorem hZeroEquiv_range :
    (LinearMap.range (homologyMap (compare f) 0).hom).map (hZeroEquiv B).toLinearMap =
      LinearMap.range f := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_, (hZeroEquiv_homologyMap f x).symm⟩
  · rintro _ ⟨a,rfl⟩
    obtain ⟨x,rfl⟩ := (hZeroEquiv A).surjective a
    exact ⟨_, ⟨x,rfl⟩, hZeroEquiv_homologyMap f x⟩

/-- 例16.21 の余核。一本の辺における零次比較の像を係数準同型の像で表す。 -/
def cokerEquiv : (cokernel (homologyMap (compare f) 0) : ModuleCat ℤ) ≃ₗ[ℤ]
    (B ⧸ LinearMap.range f) :=
  (ModuleCat.cokernelIsoRangeQuotient (homologyMap (compare f) 0)).toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ (hZeroEquiv B) (hZeroEquiv_range f))

/-- 例16.21 の `cokerEquiv` の代表公式。零次の類の標準射による像を係数の商で読む。 -/
theorem cokerEquiv_π (x : (complex B).homology 0) :
    cokerEquiv f (cokernel.π (homologyMap (compare f) 0) x) =
      Submodule.Quotient.mk (hZeroEquiv B x) := by
  rw [cokerEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    ← ModuleCat.comp_apply, ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  rfl

/-- 例16.21 の残差の計算。不一致が零で、定数対を指定値、零を通常解とすると、
定理16.20 の残差は指定した係数の剰余類に対応する。 -/
theorem cokerEquiv_residual (t : B) :
    cokerEquiv f (residual (compare f) 0 (t,t) (compatible f t) 0 (by exact map_zero _)) =
      Submodule.Quotient.mk t := by
  rw [residual_eq, cokerEquiv_π, hZeroEquiv_classOf, residualCocycle_val, map_zero, sub_zero]

end SHIGURE.Diagnostic.Specified.Edge
