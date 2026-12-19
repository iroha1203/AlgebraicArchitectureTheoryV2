import Formal.SHIGURE.Part5.Diagnostics.ConfluenceExact
import Formal.SHIGURE.Part5.Diagnostics.GlueUnit
import Formal.SHIGURE.Part5.Diagnostics.LawFamily

/-!
# 命題16.10　Law 値診断入力の二つの可視ブロック

## Implementation notes

式を一つ固定し、値の逆像を定理16.24 の領域として扱う。そこで比較するラベルは
一つなので `Unit` とし、共通の値条件には全体集合を使う。合流前の二つの値を
別ラベルのまま比較すると、同じセルの上にある二つの値の座標が同一視されない。
合流後の値の逆像は、固定した全射の上で Source ごとの評価を比較して求める。
`Area.unitIso` による唯一のラベルでの評価を使い、可視セル系の同定を
コチェイン複体の同型に移す。
`simps` により領域の支持は入力の支持へ、値条件は全体集合へ簡約する。
-/

open CategoryTheory
open SHIGURE.Diagnostic.Gluing

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Input

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W} {K : Cells} {T : Type*}
    (P : Input D K T) (l : L) (a b : Set.range (D.value l))

/-- 命題16.10 の一つの合流ブロックを扱う領域系。支持とその包含は定義16.1 の入力に従う。 -/
@[simps support values]
def confluenceArea : Area K T Unit :=
  ⟨P.support, P.mono, fun _ => Set.univ⟩

/-- 命題16.10 で式 `l` の実現値 `a` が選ぶ領域。定義16.1 の全射に沿って降下する。 -/
abbrev valueRegion : Set T :=
  labelSet D.value P.q P.surj ⟨l, a⟩

/-- 命題16.10 の領域制限から定義16.1 の合流前の可視セル系を復元する。 -/
theorem cells_part_valueRegion :
    (P.confluenceArea.part (P.valueRegion l a)).cells () = P.visible ⟨l, a⟩ := by
  rw [Area.cells_part, confluenceArea_values, Set.univ_inter]
  rfl

/-- 命題16.10 の一つの値を読むセルの判定。支持 `C` における定義16.1 の
可視性を、全射と十分性を使って Source の存在に戻す。 -/
theorem seen_valueRegion_iff (C : Set T) :
    Area.Seen C (P.valueRegion l a) (P.confluenceArea.values ()) ↔
      ∃ s, P.q s ∈ C ∧ D.value l s = a.val := by
  rw [confluenceArea_values]
  simpa only [Area.Seen, Set.mem_univ, and_true, Set.mem_inter_iff] using
    P.visible_iff ⟨l, a⟩ C

/-- 命題16.10 の合流後の可視性。定義16.1 の任意のセル支持 `C` で、
二つの値のいずれかを読む Source があれば、和集合のセルが一つ得られる。 -/
theorem seen_valueRegion_union_iff (C : Set T) :
    Area.Seen C (P.valueRegion l a ∪ P.valueRegion l b) (P.confluenceArea.values ()) ↔
      (∃ s, P.q s ∈ C ∧ D.value l s = a.val) ∨
      (∃ s, P.q s ∈ C ∧ D.value l s = b.val) := by
  rw [Area.union_iff, seen_valueRegion_iff, seen_valueRegion_iff]

/-- 命題16.10 の実セル交差。定義16.1 の同じセル支持 `C` に対して、
二つの値を実現する Source はそれぞれ独立に選ぶ。 -/
theorem seen_valueRegion_meet_iff (C : Set T) :
    (∃ t ∈ (C ∩ P.valueRegion l a) ×ˢ (C ∩ P.valueRegion l b),
      t ∈ (P.confluenceArea.meet (P.valueRegion l a) (P.valueRegion l b)).values ()) ↔
      (∃ s, P.q s ∈ C ∧ D.value l s = a.val) ∧
      (∃ s, P.q s ∈ C ∧ D.value l s = b.val) :=
  (Area.meet_iff C _ _ (P.confluenceArea.values ())).trans
    (and_congr (P.seen_valueRegion_iff l a C) (P.seen_valueRegion_iff l b C))

variable {W' : L → Type*} {E : ReadingData S L W'} (Q : Input E K T)
    (c : Set.range (E.value l))

/-- 命題16.10 の「二つの値だけが合流する」を Source ごとの評価 `h` で表す。
定義16.1 の全射を固定すると、合流後の値の逆像は二つの逆像の和集合である。 -/
theorem valueRegion_eq_union (hq : Q.q = P.q)
    (h : ∀ s, E.value l s = c.val ↔ D.value l s = a.val ∨ D.value l s = b.val) :
    Q.valueRegion l c = P.valueRegion l a ∪ P.valueRegion l b := by
  apply P.surj.preimage_injective
  rw [Set.preimage_union, valueRegion, valueRegion, valueRegion,
    preimage_labelSet D.value P.q P.surj P.sufficient,
    preimage_labelSet D.value P.q P.surj P.sufficient]
  conv_lhs => lhs; rw [← hq]
  rw [preimage_labelSet E.value Q.q Q.surj Q.sufficient]
  exact Set.ext h

/-- 命題16.10 の合流後の可視ブロックの同定。全射と支持を固定し、二値だけが
合流する評価条件 `h` のもとで、合流後の定義16.1 の可視セル系を得る。 -/
theorem cells_part_union_eq_visible (hq : Q.q = P.q) (hs : Q.support = P.support)
    (h : ∀ s, E.value l s = c.val ↔ D.value l s = a.val ∨ D.value l s = b.val) :
    (P.confluenceArea.part (P.valueRegion l a ∪ P.valueRegion l b)).cells () =
      Q.visible ⟨l, c⟩ := by
  rw [← P.valueRegion_eq_union l a b Q c hq h, Area.cells_part,
    confluenceArea_values, Set.univ_inter, Input.visible]
  congr 1
  exact hs.symm

variable (Λ : Type*) [CommRing Λ]

/-- 命題16.10 の合流前の各領域の複体。定義16.1 の可視セル系のコチェインへ
唯一のラベルで評価する。 -/
def valueRegionIso :
    (P.confluenceArea.part (P.valueRegion l a)).complex Λ ≅ (P.visible ⟨l, a⟩).cochains Λ :=
  (P.confluenceArea.part (P.valueRegion l a)).unitIso Λ ≪≫
    eqToIso (congrArg (fun M : Cells => M.cochains Λ) (P.cells_part_valueRegion l a))

/-- 命題16.10 の和集合の複体。全射と支持を固定した二値合流 `h` から、
合流後の定義16.1 の値成分との複体同型を得る。 -/
def confluenceUnionIso (hq : Q.q = P.q) (hs : Q.support = P.support)
    (h : ∀ s, E.value l s = c.val ↔ D.value l s = a.val ∨ D.value l s = b.val) :
    (P.confluenceArea.part (P.valueRegion l a ∪ P.valueRegion l b)).complex Λ ≅
      (Q.visible ⟨l, c⟩).cochains Λ :=
  (P.confluenceArea.part (P.valueRegion l a ∪ P.valueRegion l b)).unitIso Λ ≪≫
    eqToIso (congrArg (fun M : Cells => M.cochains Λ)
      (P.cells_part_union_eq_visible l a b Q c hq hs h))

/-- 命題16.10 の短完全列。定義16.1 の係数環と同じ式の二つの実現値に
定理16.24 の二領域の制限と差制限を適用する。 -/
theorem confluence_short :
    (P.confluenceArea.row Λ (P.valueRegion l a) (P.valueRegion l b)).ShortExact :=
  P.confluenceArea.short Λ _ _

/-- 命題16.10 の同型判定。定義16.1 の同じ式の二つの実現値が選ぶ領域に対し、
任意の診断係数環で合流後から合流前への一次制限を判定する。 -/
theorem isIso_confluence_toLocal_one_iff :
    IsIso (P.confluenceArea.toLocal Λ (P.valueRegion l a) (P.valueRegion l b) 1) ↔
      Function.Surjective
        (P.confluenceArea.toMeet Λ (P.valueRegion l a) (P.valueRegion l b) 0).hom ∧
      P.confluenceArea.toMeet Λ (P.valueRegion l a) (P.valueRegion l b) 1 = 0 :=
  P.confluenceArea.isIso_toLocal_one_iff Λ _ _

end SHIGURE.Diagnostic.Input
