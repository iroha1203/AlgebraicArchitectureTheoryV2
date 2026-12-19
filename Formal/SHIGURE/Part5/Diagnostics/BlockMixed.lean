import Formal.SHIGURE.Part5.Diagnostics.BlockMatrix

/-!
# 定理16.6　混在面の列と持ち上げグラフの端点差

## Implementation notes

構成16.5 の Γ の辺と頂点から原始行列の添字へ戻すとき、粗辺だけを忘れて細セルの出現を保つ。
Γ の向きは負号の付く e02 を始点とする。もう一方の写る辺と始点が同じ出現なら
二項の差は自動的に消えるので、辺の相異やグラフの単純性は仮定しない。
-/

open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image

variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible) {e : M.E}

/-- 構成16.5 の Γ の辺を定理16.6 の列添字に移す。命題16.2 の辺の像を使う。 -/
def asMixed (f : OverMixed m e) : MixedFace m :=
  ⟨f.val, f.property.1, Option.isSome_iff_exists.mpr ⟨e, f.property.2⟩⟩

/-- 構成16.5 の Γ の頂点を定理16.6 の行添字に移す。命題16.2 の辺の像を使う。 -/
def asHorizontal (a : OverEdge m e) : HorizontalEdge m :=
  ⟨a.val, Option.isSome_iff_exists.mpr ⟨e, a.property⟩⟩

/-- 構成16.5 の混在面の e02 の像を取ると、定理16.6 の全ての混在列を Γ の辺から得る。 -/
theorem exists_overMixed (x : MixedFace m) :
    ∃ e, ∃ f : OverMixed m e, asMixed m f = x := by
  obtain ⟨e, h⟩ := Option.isSome_iff_exists.mp x.property.2
  exact ⟨e, ⟨x.val, x.property.1, h⟩, rfl⟩

/-- 定理16.6 の D の行。命題16.2 の零和から `mixed_cases` で選んだ唯一の退化辺を取る。 -/
def collapsedSide (f : OverMixed m e) : VerticalEdge m := by
  classical
  exact if h : m.e (K.e01 f.val) = none then ⟨K.e01 f.val, h⟩ else
    ⟨K.e12 f.val, ((mixed_cases m hm f).resolve_left fun p => h p.1).2⟩

/-- 定理16.6 の `collapsedSide` の計算。構成16.5 の第一の混在型で e01 が退化する。 -/
theorem collapsedSide_left (f : OverMixed m e) (h : m.e (K.e01 f.val) = none) :
    (collapsedSide m hm f).val = K.e01 f.val := by
  classical
  rw [collapsedSide, dif_pos h]

/-- 定理16.6 の `collapsedSide` の計算。構成16.5 の第二の混在型で e12 が退化する。 -/
theorem collapsedSide_right (f : OverMixed m e) (h : m.e (K.e01 f.val) = some e) :
    (collapsedSide m hm f).val = K.e12 f.val := by
  classical
  rw [collapsedSide, dif_neg (show m.e (K.e01 f.val) ≠ none by rw [h]; simp)]

/-- 定理16.6 の `joinEdge` の補題。構成16.5 の分割に沿って一辺と二辺の差を戻す。 -/
private theorem join_mixed (a : VerticalEdge m) (b c : HorizontalEdge m) :
    joinEdge m (single a 1, single b 1 - single c 1) =
      single a.val 1 + (single b.val 1 - single c.val 1) := by
  rw [← joinEdge_v m a, ← joinEdge_h m b, ← joinEdge_h m c, ← map_sub, ← map_add]
  simp

/-- 定理16.6 の混在列。命題16.2 の整合性から、構成16.5 の両方の混在型で
原始微分の正の項が退化辺と Γ の終点に分かれる。 -/
theorem colM_single (f : OverMixed m e) :
    colM m (single (asMixed m f) 1) =
      (single (collapsedSide m hm f) 1,
        single (asHorizontal m (other m hm f)) 1 -
          single (asHorizontal m ((gamma m hm e).s f)) 1) := by
  apply (joinEdge m).injective
  rw [colM_apply, join_upper, joinFace_m, Cells.boundary2_single, join_mixed]
  change single (K.e01 f.val) 1 - single (K.e02 f.val) 1 + single (K.e12 f.val) 1 =
    single (collapsedSide m hm f).val 1 +
      (single (other m hm f).val 1 - single (K.e02 f.val) 1)
  rcases mixed_cases m hm f with ⟨h, _⟩ | ⟨h, _⟩
  · rw [collapsedSide_left m hm f h, other_left m hm f h]
    abel
  · rw [collapsedSide_right m hm f h, other_right m hm f h, add_comm]

/-- 定理16.6 の D の列。命題16.2 の整合性の下で退化辺の係数は常に正の 1。 -/
theorem D_single (f : OverMixed m e) :
    D m (single (asMixed m f) 1) = single (collapsedSide m hm f) 1 := by
  rw [D_apply, colM_single m hm]

/-- 定理16.6 の B の列。命題16.2 の整合性の下で構成16.5 の Γ の終点から始点を引く。 -/
theorem B_single (f : OverMixed m e) :
    B m (single (asMixed m f) 1) =
      single (asHorizontal m (other m hm f)) 1 -
        single (asHorizontal m ((gamma m hm e).s f)) 1 := by
  rw [B_apply, colM_single m hm]

end SHIGURE.Diagnostic.Image
