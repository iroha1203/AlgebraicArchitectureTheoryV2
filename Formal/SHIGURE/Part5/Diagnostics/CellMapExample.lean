import Formal.SHIGURE.Part5.Diagnostics.FamilyMap
import Formal.SHIGURE.Part5.Diagnostics.CellMap
import Formal.SHIGURE.Part5.Diagnostics.LawApplication

/-!
# 命題16.2　同じ交差の出現と支持の比較

## Implementation notes

定義16.1 の二被覆と実際の reading を使う。頂点に現れる値を両端で別々に選ぶと交差上では実現しない場合がある。
-/

noncomputable section
namespace SHIGURE.Diagnostic

open CategoryTheory
namespace CoverExample

/-- 命題16.2 の支持条件の肯定例。定義16.1 の二被覆から得た入力を使う。 -/
theorem maps_input :
    (CellMap.identity diagram.cells).MapsSupport id input.support input.support :=
  CellMap.maps_identity _

/-- 命題16.2 の支持条件の否定例。細側の辺支持を頂点の交差まで広げると失敗する。 -/
theorem fails_support :
    ¬ (CellMap.identity diagram.cells).MapsSupport id
      (Support.generated diagram.cells support.v) support := by
  intro h
  obtain ⟨⟨t,ht,he⟩,hn⟩ := spurious_edge false
  exact hn ⟨t, h.edge (true, false) (true, false) rfl ht, he⟩

/-- 命題16.2 の面条件を検査する。辺を保ち、全ての面をつぶす。否定例では同じ辺が三回現れる面を使う。 -/
def eraseFace : CellMap diagram.cells diagram.cells := ⟨id, some, fun _ => none⟩

/-- 命題16.2 の否定例。三辺が残ると整数の交代和が消えない。 -/
theorem fails_cancel : ¬ eraseFace.Compatible := by
  intro h
  have h₁ := h.cancel (false,false) rfl
  let e : diagram.cells.E := (false,false)
  change Finsupp.single e (1 : ℤ) - Finsupp.single e 1 + Finsupp.single e 1 = 0 at h₁
  rw [sub_self, zero_add] at h₁
  exact one_ne_zero (by simpa using DFunLike.congr_fun h₁ e : (1 : ℤ) = 0)

/-- 命題16.2 の肯定例。全辺・全面をつぶし、頂点を一つに送る。 -/
def collapseAll : CellMap diagram.cells diagram.cells := ⟨fun _ => false, fun _ => none, fun _ => none⟩

/-- 命題16.2 の整数条件は全辺が消える場合にも成立する。 -/
theorem collapse_compatible : collapseAll.Compatible where
  edge _ _ h := by cases h
  collapse _ _ := rfl
  face _ _ h := by cases h
  cancel _ _ := by simp [collapseAll]

/-- 命題16.2 の支持条件は頂点でだけ検査すれば足りる退化例。 -/
theorem collapse_maps : collapseAll.MapsSupport id input.support input.support where
  vertex _ t _ := by cases t; exact vertex_mem false
  edge _ _ h := by cases h
  face _ _ h := by cases h

/-- 命題16.2 の恒等比較から得る各ラベルの射は実際の複体で恒等を与える。 -/
theorem family_identity (Λ : Type*) [CommRing Λ] :
    Family.map (fun a => 𝟙 ((input.visible a).short Λ)) = 𝟙 (input.complex Λ) :=
  Family.map_id input.visible Λ

end CoverExample

end SHIGURE.Diagnostic
