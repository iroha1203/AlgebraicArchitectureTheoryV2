import Formal.SHIGURE.Part5.Geometry.IndicatorRead

/-!
# 補題D.2　全支持の値における辺コサイクルの原始元

## Implementation notes

全支持の Source を可視性の証人に使い、頂点 0 からの辺と三角形を直接
定義16.1 の可視セル系に取る。周囲セル系との同型を介する際に必要な
座標の移送を省き、端点差と三辺の符号をそのまま使える。
-/

universe v
namespace SHIGURE.Diagnostic.Indicator

variable {r : ℕ} {W : Type v} {Λ : Type*} [CommRing Λ]

/-- 補題D.2 の全支持の場合を扱う補助定理。幾何点での評価値に相当する `a` について、
ラベル `i` が全支持の値という場合分け `h` と、任意の診断係数環上での
辺コサイクル条件 `hz` は同補題の証明に由来する。 -/
theorem exists_primitive_of_full (a : Source r → W) (i : Value a) (h : i.2.val = a none)
    (z : ((diagram a).visible i).E → Λ)
    (hz : ∀ f, z (((diagram a).visible i).e01 f) - z (((diagram a).visible i).e02 f) +
      z (((diagram a).visible i).e12 f) = 0) :
    ∃ x : ((diagram a).visible i).V → Λ, ∀ e,
      x (((diagram a).visible i).t e) - x (((diagram a).visible i).s e) = z e := by
  have mem (e : Edge r) : none ∈ (support r).e e := ⟨none_mem _, none_mem _⟩
  let edge (e : Edge r) : ((diagram a).visible i).E :=
    ⟨e, (seen_iff a i ((support r).e e)).mpr ⟨none, mem e, h.symm⟩⟩
  let x (v : Vertex r) : Λ := if hv : 0 < v then z (edge ⟨(0, v), hv⟩) else 0
  refine ⟨fun v => x v.val, ?_⟩
  rintro ⟨⟨⟨u, v⟩, huv⟩, _⟩
  change x v - x u = z (edge ⟨(u, v), huv⟩)
  rcases (Fin.zero_le u).eq_or_lt with rfl | hu
  · dsimp only [x]
    rw [dif_pos huv, dif_neg (lt_irrefl _), sub_zero]
  · let t : Face r := ⟨(0, u, v), hu, huv⟩
    let f : ((diagram a).visible i).F :=
      ⟨t, (seen_iff a i ((support r).f t)).mpr
        ⟨none, ⟨⟨mem _, mem _⟩, mem _⟩, h.symm⟩⟩
    dsimp only [x]
    rw [dif_pos (hu.trans huv), dif_pos hu, ← neg_sub]
    exact (eq_neg_of_add_eq_zero_right (hz f)).symm

end SHIGURE.Diagnostic.Indicator
