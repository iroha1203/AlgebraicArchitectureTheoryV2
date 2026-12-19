import Formal.SHIGURE.Part5.Diagnostics.ConfluenceCoordinates

/-!
# 命題16.10　交差の実セル上の交代列

## Implementation notes

`Occurrence` の関数とセルごとの直積を `coords` で比較して、横方向の完全性を移す。
この方法では同じセルの異なる交差における座標を保ったまま、原像を実セルの
関数に戻せる。次数の上限だけを述べるときは、有限添字の順序を証明内で選ぶ。
-/

namespace SHIGURE.Diagnostic.Confluence

variable {ι T X : Type*} [Fintype ι] (A : ι → Set T) (n : ℕ)
    (p : X → Set T) (Λ : Type*) [CommRing Λ]

/-- 命題16.10 の有限性。値の総数を超える交差次数では、定義16.1 のセル支持 p の
どの座標も消える。有限添字に順序を入れて `sectionsComplex_isZero` を適用する。 -/
theorem occurrence_subsingleton (hn : Fintype.card ι < n) :
    Subsingleton (Occurrence p A n → Λ) := by
  letI := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  haveI : Subsingleton (Sections (fun x => blocks A (p x)) n Λ) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (sectionsComplex_isZero (fun x => blocks A (p x)) Λ hn)
  exact (coords A n p Λ).injective.subsingleton

variable [LinearOrder ι]

/-- 命題16.10 の `coords` の比較公式。任意の添字順序に対し、交差の実セルの
交代微分は定義16.1 のセルごとの表示で `horizontal` に一致する。 -/
theorem coords_alternating (z : Occurrence p A n → Λ) :
    coords A (n+1) p Λ (alternating A n p Λ z) =
      horizontal (fun x => blocks A (p x)) n Λ (coords A n p Λ z) :=
  (coords A (n+1) p Λ).apply_symm_apply _

/-- 命題16.10 の実交差上の二乗零。定義16.1 の係数環上でセルごとの二乗零を移す。 -/
theorem alternating_alternating (z : Occurrence p A n → Λ) :
    alternating A (n+1) p Λ (alternating A n p Λ z) = 0 := by
  apply (coords A (n+2) p Λ).injective
  rw [coords_alternating, coords_alternating, horizontal_horizontal, map_zero]

/-- 命題16.10 の増大の単射性。定義16.1 の支持 p 上の和集合の座標を
セルごとに並べ、各ブロックへの制限から復元する。 -/
theorem alternating_zero_injective : Function.Injective (alternating A 0 p Λ) := by
  intro z w h
  apply (coords A 0 p Λ).injective
  apply horizontal_zero_injective (fun x => blocks A (p x)) Λ
  rw [← coords_alternating, ← coords_alternating, h]

/-- 命題16.10 の各交差次数での完全性。定義16.1 の任意の係数環について、
セルごとの原像を `coords` の逆で実交差上の関数に移す。 -/
theorem alternating_exact :
    Function.Exact (alternating A n p Λ) (alternating A (n+1) p Λ) := by
  intro z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := (horizontal_exact (fun x => blocks A (p x)) Λ n
      (coords A (n+1) p Λ z)).mp (by rw [← coords_alternating, hz, map_zero])
    refine ⟨(coords A n p Λ).symm w, (coords A (n+1) p Λ).injective ?_⟩
    rw [coords_alternating, LinearEquiv.apply_symm_apply, hw]
  · rintro ⟨w, rfl⟩
    exact alternating_alternating A n p Λ w

end SHIGURE.Diagnostic.Confluence
