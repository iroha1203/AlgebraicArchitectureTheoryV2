import Formal.SHIGURE.Part5.Diagnostics.DeformBoth

/-!
# 定理16.22　逆縮約を含む有限列の鎖ホモトピー同値の合成

## Implementation notes

逆縮約を含む列では、始点と終点のどちらで往復しても恒等写像との差が生じうる。
そこで `Strong.trans` の片側の恒等式を仮定せず、式(16.22a) のホモトピーの合成則を
各端点から見た順序で適用する。支持包含を項ごとに追えるよう、`simps` は合成の
射影を二つの鎖写像の合成、往復の合成、各次数の線形写像の適用と和へ簡約する。
-/

universe u r
noncomputable section
namespace SHIGURE.Diagnostic.Deformation

variable {K L M : Cells.{u}} {Λ : Type r} [CommRing Λ]

/-- 定理16.22 の有限合成を支える `RoundTrip` の API。本文の可換係数環上で、
隣り合う二つの往復の式から、始点でのホモトピーを `h + b k a` と構成する。 -/
@[simps! h₀_apply h₁_apply]
def RoundTrip.trans {a : Chain K L Λ} {b : Chain L K Λ} {c : Chain L M Λ} {e : Chain M L Λ}
    (h : RoundTrip a b) (k : RoundTrip c e) : RoundTrip (c.comp a) (b.comp e) where
  h₀ := h.h₀ + b.e.comp (k.h₀.comp a.v)
  h₁ := h.h₁ + b.f.comp (k.h₁.comp a.e)
  hom₀ x := by
    simp only [Chain.comp_v_apply, LinearMap.add_apply, LinearMap.comp_apply]
    rw [← sub_add_sub_cancel x (b.v (a.v x)), ← map_sub, h.hom₀, k.hom₀, map_add, b.comm₁]
  hom₁ x := by
    simp only [Chain.comp_e_apply, LinearMap.add_apply, LinearMap.comp_apply]
    rw [← sub_add_sub_cancel x (b.e (a.e x)), ← map_sub, h.hom₁, k.hom₁, map_add, map_add,
      b.comm₂, a.comm₁, add_add_add_comm]
  hom₂ x := by
    simp only [Chain.comp_f_apply, LinearMap.add_apply, LinearMap.comp_apply]
    rw [← sub_add_sub_cancel x (b.f (a.f x)), ← map_sub, h.hom₂, k.hom₂, a.comm₂]

/-- 定理16.22 の有限列の帰納段階。本文の可換係数環上で、隣り合う二つの鎖ホモトピー
同値を合成する。各基本変形の同値は `Strong.both` と逆向きの `Both.symm` で得る。 -/
@[simps hom inv left right]
def Both.trans (d : Both K L Λ) (q : Both L M Λ) : Both K M Λ where
  hom := q.hom.comp d.hom
  inv := d.inv.comp q.inv
  left := d.left.trans q.left
  right := q.right.trans d.right

end SHIGURE.Diagnostic.Deformation
