import Formal.SHIGURE.Part5.Diagnostics.DeformCoherent

/-!
# 定理16.22　両端のホモトピーの自然性と有限合成

## Implementation notes

式(16.22a)の合成で、始点側のホモトピーは第一段の項と第二段の項を第一段の
鎖写像で挟んだものの和になる。後者で比較写像を順に移すと、両方向の鎖写像の
可換性が一度ずつ必要になる。終点側では順序と向きを反転し、
第二段の鎖写像で第一段の項を挟む。
-/

universe u r
namespace SHIGURE.Diagnostic.Deformation.Both.Coherent

variable {K L M K' L' M' : Cells.{u}} {Λ : Type r} [CommRing Λ]
  {i : Chain K K' Λ} {j : Chain L L' Λ} {k : Chain M M' Λ}
  {a : Both K L Λ} {b : Both K' L' Λ} {c : Both L M Λ} {d : Both L' M' Λ}

/-- 定理16.22 の合成則の補題。両段の自然性から、始点の頂点から辺への項を比較する。 -/
private theorem trans_left₀ (h : a.Coherent b i j) (g : c.Coherent d j k) (x : K.V →₀ Λ) :
    i.e ((a.trans c).left.h₀ x) = (b.trans d).left.h₀ (i.v x) := by
  have e (y) : i.e (a.inv.e y) = b.inv.e (j.e y) := congrArg (fun p => p.e y) h.maps.2
  have v : j.v (a.hom.v x) = b.hom.v (i.v x) := congrArg (fun p => p.v x) h.maps.1
  rw [Both.trans_left, Both.trans_left, RoundTrip.trans_h₀_apply, RoundTrip.trans_h₀_apply,
    map_add, h.l₀, e, g.l₀, v]

/-- 定理16.22 の合成則の補題。両段の自然性から、始点の辺から面への項を比較する。 -/
private theorem trans_left₁ (h : a.Coherent b i j) (g : c.Coherent d j k) (x : K.E →₀ Λ) :
    i.f ((a.trans c).left.h₁ x) = (b.trans d).left.h₁ (i.e x) := by
  have f (y) : i.f (a.inv.f y) = b.inv.f (j.f y) := congrArg (fun p => p.f y) h.maps.2
  have e : j.e (a.hom.e x) = b.hom.e (i.e x) := congrArg (fun p => p.e x) h.maps.1
  rw [Both.trans_left, Both.trans_left, RoundTrip.trans_h₁_apply, RoundTrip.trans_h₁_apply,
    map_add, h.l₁, f, g.l₁, e]

/-- 定理16.22 の合成則の補題。両段の自然性から、終点の頂点から辺への項を比較する。 -/
private theorem trans_right₀ (h : a.Coherent b i j) (g : c.Coherent d j k) (x : M.V →₀ Λ) :
    k.e ((a.trans c).right.h₀ x) = (b.trans d).right.h₀ (k.v x) := by
  have e (y) : k.e (c.hom.e y) = d.hom.e (j.e y) := congrArg (fun p => p.e y) g.maps.1
  have v : j.v (c.inv.v x) = d.inv.v (k.v x) := congrArg (fun p => p.v x) g.maps.2
  rw [Both.trans_right, Both.trans_right, RoundTrip.trans_h₀_apply, RoundTrip.trans_h₀_apply,
    map_add, g.r₀, e, h.r₀, v]

/-- 定理16.22 の合成則の補題。両段の自然性から、終点の辺から面への項を比較する。 -/
private theorem trans_right₁ (h : a.Coherent b i j) (g : c.Coherent d j k) (x : M.E →₀ Λ) :
    k.f ((a.trans c).right.h₁ x) = (b.trans d).right.h₁ (k.e x) := by
  have f (y) : k.f (c.hom.f y) = d.hom.f (j.f y) := congrArg (fun p => p.f y) g.maps.1
  have e : j.e (c.inv.e x) = d.inv.e (k.e x) := congrArg (fun p => p.e x) g.maps.2
  rw [Both.trans_right, Both.trans_right, RoundTrip.trans_h₁_apply, RoundTrip.trans_h₁_apply,
    map_add, g.r₁, f, h.r₁, e]

/-- 定理16.22 の有限合成で使う `Both.Coherent` の API。本文の可換環上で、各段の
鎖写像と両端のホモトピーの自然性から、合成後の同じ可換性を得る。 -/
theorem trans (h : a.Coherent b i j) (g : c.Coherent d j k) :
    (a.trans c).Coherent (b.trans d) i k :=
  ⟨Both.trans_square h.maps g.maps, trans_left₀ h g, trans_left₁ h g,
    trans_right₀ h g, trans_right₁ h g⟩

end SHIGURE.Diagnostic.Deformation.Both.Coherent
