import Formal.SHIGURE.Part5.Diagnostics.DeformSquare
import Formal.SHIGURE.Part5.Diagnostics.DeformSeries

/-!
# 定理16.22　基本変形の有限列と支持部分集合の包含

## Implementation notes

隣り合う二つの可換な正方形を鎖写像の結合律で合成する。
各次数の基底計算を繰り返さず、逆方向では二つの正方形を逆順につなぐ。
包含を一般の鎖写像として扱うことで、支持の台集合が変わる細分にも同じ合成則を使える。
-/

universe u v w r
namespace SHIGURE.Diagnostic.Deformation

variable {K L M K' L' M' : Cells.{u}}

/-- 定理16.22 の `Both.trans` の API。本文の可換環上で、各段の両方向の可換性
（基本変形では `Basic.square`）から合成の両方向の可換性を導く。 -/
theorem Both.trans_square {Λ : Type r} [CommRing Λ]
    {i : Chain K K' Λ} {j : Chain L L' Λ} {k : Chain M M' Λ}
    {a : Both K L Λ} {b : Both K' L' Λ} {c : Both L M Λ} {d : Both L' M' Λ}
    (h : j.comp a.hom = b.hom.comp i ∧ i.comp a.inv = b.inv.comp j)
    (g : k.comp c.hom = d.hom.comp j ∧ j.comp c.inv = d.inv.comp k) :
    k.comp (a.trans c).hom = (b.trans d).hom.comp i ∧
    i.comp (a.trans c).inv = (b.trans d).inv.comp k := by
  constructor
  · rw [trans_hom, trans_hom, ← Chain.assoc, g.1, Chain.assoc, h.1, Chain.assoc]
  · rw [trans_inv, trans_inv, ← Chain.assoc, h.2, Chain.assoc, g.2, Chain.assoc]

/-- 定理16.22 の有限列の自然性。定義16.1 の始点の face 単調性と本文の可換環、
任意の支持部分集合の包含から、順方向と逆方向の鎖写像の可換性を同時に得る。 -/
theorem Series.square {T : Type v} {U : Support K T} {W : Support L T} {A B : Set T}
    (s : Series.{u,v,w} U W) (Λ : Type r) [CommRing Λ] (hu : U.FaceMono) (h : A ⊆ B) :
    (Chain.inclusion Λ (s.mono hu) h).comp (s.both Λ hu A).hom =
      (s.both Λ hu B).hom.comp (Chain.inclusion Λ hu h) ∧
    (Chain.inclusion Λ hu h).comp (s.both Λ hu A).inv =
      (s.both Λ hu B).inv.comp (Chain.inclusion Λ (s.mono hu) h) := by
  induction s with
  | nil => exact ⟨rfl, rfl⟩
  | cons d s ih =>
    rw [both_cons, both_cons]
    exact Both.trans_square (d.square Λ hu h) (ih (d.mono hu))

end SHIGURE.Diagnostic.Deformation
