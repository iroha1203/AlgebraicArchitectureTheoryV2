import Formal.SHIGURE.Part5.Diagnostics.DeformChain

/-!
# 定理16.22　強変形収縮の合成

## Implementation notes

式(16.22a)の合成を、定義16.1 の三つの自由加群で `LinearMap.comp` と和により構成する。
ホモトピー同値の存在だけでは、支持への制限に使う `h₂ + s₂ h₁ r₂` の各成分を取り出せない。
そのため `Strong.trans` は二つの鎖写像とホモトピーの式を保持し、射影補題で各鎖への
作用を計算できるようにする。
`simps` の生成補題は合成の各成分を個々の写像の適用と和に戻す向きにだけ簡約し、定義全体の展開を避ける。
-/

universe u w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation

variable {K L M : Cells.{u}} {Λ : Type w} [CommRing Λ]

/-- 定理16.22 の合成に使う鎖写像の API。本文の可換係数環と二つの鎖写像から、
頂点・辺・面の各次数で先に `a`、次に `b` を適用する。 -/
@[simps! v_apply e_apply f_apply]
def Chain.comp (b : Chain L M Λ) (a : Chain K L Λ) : Chain K M Λ where
  v := b.v.comp a.v
  e := b.e.comp a.e
  f := b.f.comp a.f
  comm₁ x := (b.comm₁ (a.e x)).trans (congrArg b.v (a.comm₁ x))
  comm₂ x := (b.comm₂ (a.f x)).trans (congrArg b.e (a.comm₂ x))

/-- 式(16.22a)の合成で各次数に使う差の分解。定理16.22 の `s₂` の線形性を用いる。 -/
private theorem split_sub {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module Λ X] [Module Λ Y] (s : X →ₗ[Λ] Y) (x : Y) (y z : X) :
    x - s z = (x - s y) + s (y - z) := by
  rw [map_sub, sub_add_sub_cancel]

/-- 定理16.22 の有限列の帰納段階。本文の任意の可換係数環上で、隣り合う二つの
収縮 `a`, `b` の式(16.22a)から合成の同じ式を導く。射影は `r₁ r₂`, `s₂ s₁` と
各次数の `h₂ + s₂ h₁ r₂` に簡約する。 -/
@[simps! r s h₀_apply h₁_apply]
def Strong.trans (a : Strong K L Λ) (b : Strong L M Λ) : Strong K M Λ where
  r := a.r.comp b.r
  s := b.s.comp a.s
  h₀ := b.h₀ + b.s.e.comp (a.h₀.comp b.r.v)
  h₁ := b.h₁ + b.s.f.comp (a.h₁.comp b.r.e)
  rs₀ x := by rw [Chain.comp_v_apply, Chain.comp_v_apply, b.rs₀, a.rs₀]
  rs₁ x := by rw [Chain.comp_e_apply, Chain.comp_e_apply, b.rs₁, a.rs₁]
  rs₂ x := by rw [Chain.comp_f_apply, Chain.comp_f_apply, b.rs₂, a.rs₂]
  hom₀ x := by
    simp only [Chain.comp_v_apply, LinearMap.add_apply, LinearMap.comp_apply]
    rw [split_sub b.s.v x (b.r.v x), b.hom₀, a.hom₀, map_add, b.s.comm₁]
  hom₁ x := by
    simp only [Chain.comp_e_apply, LinearMap.add_apply, LinearMap.comp_apply]
    rw [split_sub b.s.e x (b.r.e x), b.hom₁, a.hom₁, map_add, map_add,
      b.s.comm₂, b.r.comm₁, add_add_add_comm]
  hom₂ x := by
    simp only [Chain.comp_f_apply, LinearMap.add_apply, LinearMap.comp_apply]
    rw [split_sub b.s.f x (b.r.f x), b.hom₂, a.hom₂, b.r.comm₂]

end SHIGURE.Diagnostic.Deformation
