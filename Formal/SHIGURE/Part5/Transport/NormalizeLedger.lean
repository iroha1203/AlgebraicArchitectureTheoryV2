import Formal.SHIGURE.Part5.Transport.Normalize
import Formal.SHIGURE.Part5.Transport.NormalizeSection
import Formal.SHIGURE.Part5.Transport.LedgerComparison

/-!
# 例15.5　分割台帳の正規化と振り替え

## Implementation notes

例14.8 の `Over R` では read だけが射の条件になる。ここでは第9章の
`UnarySystem R R` の操作名に入金額、観測値に公開残高を取り、apply の保存も課す。
振替額が零のときも判定できるよう、像に残る条件を任意可換環で求める。
compact を含む変更は例14.8 と同じ第7章の語翻訳で比較する。
-/

open CategoryTheory CategoryTheory.Idempotents SHIGURE.QuotientsSymmetry
open SHIGURE.SemanticChanges SHIGURE.SemanticChanges.Ledger

universe u
namespace SHIGURE.Transport.Normalization.LedgerApplication

variable (R : Type u) [CommRing R]

/-- 例14.8 の分割台帳。第一成分に入金し、和を読む。 -/
def splitSystem : UnarySystem R R where
  State := R × R
  operation a x := Account.deposit x a
  observe := splitRead R

/-- 例15.5 の単一台帳。残高に直接入金し、そのまま読む。 -/
def singleSystem : UnarySystem R R where
  State := R
  operation a z := z + a
  observe := atomicRead R

/-- 例14.8 の射影に apply の保存を加えた例15.5 の商。 -/
def q : splitSystem R ⟶ singleSystem R where
  toFun := (Account.projection R).left
  operation_comm a x := Account.projection_apply_op x a
  observe_comm x := Account.projection_read x

/-- 例15.5 の切断。第二成分を零に取るので第一成分への入金を保つ。 -/
def s : singleSystem R ⟶ splitSystem R where
  toFun z := (z, 0)
  operation_comm _ _ := rfl
  observe_comm z := add_zero (show R from z)

/-- 例15.5 の商の状態写像は二成分の和。 -/
theorem q_apply (x y : R) : (q R).toFun (x, y) = x + y := rfl

/-- 例15.5 の切断は公開量を第一成分に置く。 -/
theorem s_apply (z : R) : (s R).toFun z = (z, (0 : R)) := rfl

/-- 例15.5 の切断等式を read と apply を保つ射の等式として得る。 -/
theorem section_q : s R ≫ q R = 𝟙 (singleSystem R) :=
  UnarySystem.Hom.ext (funext fun z : R => add_zero z)

/-- 定理9.8 に渡す例15.5 の分裂。 -/
def ledgerSplitting : Splitting (UnarySystem R R) :=
  ⟨splitSystem R, singleSystem R, q R, s R, section_q R⟩

/-- 式(9.6) が分割台帳上に与える例15.5 の保存冪等射。 -/
def d : CommutingIdempotent (UnarySystem R R) :=
  (splittingToIdempotent _).obj (ledgerSplitting R)

/-- 例15.5 の正規化はこの商と切断の合成である。 -/
theorem q_s : q R ≫ s R = (d R).map := rfl

/-- 例15.5 の正規化は例14.8 の内部表示の変更と同じ状態写像を持つ。 -/
theorem d_apply (x : R × R) :
    (d R).map.toFun x = (Account.change R).left x := rfl

/-- 例15.5 の正規化の成分表示。 -/
theorem d_pair (x y : R) : (d R).map.toFun (x, y) = (x + y, (0 : R)) := rfl

/-- 定義15.3 の分裂による同型を例15.5 の台帳に適用する。 -/
noncomputable def ledgerKaroubiIso :
    (⟨splitSystem R, (d R).map, (d R).idempotent⟩ : Karoubi (UnarySystem R R)) ≅
      (toKaroubi _).obj (singleSystem R) :=
  splitIso _ (q R) (s R) (section_q R) (q_s R) (d R).idempotent

/-- 例15.5 の Karoubi 圏の順逆射はそれぞれ商と切断。 -/
theorem ledgerKaroubiIso_maps :
    (ledgerKaroubiIso R).hom.f = q R ∧ (ledgerKaroubiIso R).inv.f = s R :=
  ⟨rfl, rfl⟩

/-- 例15.5 の実像と単一台帳の同型を、定理9.8 の分裂の単位から得る。 -/
noncomputable def ledgerImageIso : (d R).imageSystem ≅ singleSystem R :=
  (sectionImageIso (ledgerSplitting R)).symm

/-- 例15.5 の実像上の順射は、Karoubi 圏の同型の順射の制限である。 -/
theorem ledgerImageIso_hom (x : Set.range (d R).map.toFun) :
    (ledgerImageIso R).hom.toFun x = (ledgerKaroubiIso R).hom.f.toFun x.val :=
  sectionImageIso_inv_apply (ledgerSplitting R) x

/-- 例15.5 の実像への逆射は、Karoubi 圏の逆射の値をそのまま代表に選ぶ。 -/
theorem ledgerImageIso_inv (z : R) :
    ((ledgerImageIso R).inv.toFun z).val = (ledgerKaroubiIso R).inv.f.toFun z :=
  sectionImageIso_hom_apply (ledgerSplitting R) z

/-- 例15.5 の実像は第二成分が零の状態全体である。 -/
theorem mem_image_iff (x : R × R) : x ∈ Set.range (d R).map.toFun ↔ x.2 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro h
    refine ⟨x, ?_⟩
    change (x.1 + x.2, (0 : R)) = x
    exact Prod.ext (by rw [h, add_zero]) h.symm

/-- 例15.5 の切断の値に対する compact の実行を例14.8 の操作から計算する。 -/
theorem compact_step (z t : R) :
    (split R 1 (-1)).step (s := .state) (t := .state) (.compact t) ((s R).toFun z) =
      Part.some (z - t, t) := by
  rw [Account.compact_eq]
  exact congrArg Part.some (Prod.ext rfl (zero_add t))

/-- 例15.5 の振り替えが冪等射の像に残るのは振替額が零の場合に限る。 -/
theorem compact_mem_image_iff (z t : R) :
    Account.transfer ((s R).toFun z) t ∈ Set.range (d R).map.toFun ↔ t = 0 := by
  rw [mem_image_iff]
  change 0 + t = 0 ↔ _
  rw [zero_add]

/-- 例15.5 の非零の振り替えは切断が選んだどの代表も像の外に送る。 -/
theorem compact_not_mem_image (z t : R) (ht : t ≠ 0) :
    Account.transfer ((s R).toFun z) t ∉ Set.range (d R).map.toFun :=
  mt (compact_mem_image_iff R z t).mp ht

/-- 例15.5 の非零の compact を同名の操作で保存することは、
単一台帳側でどのような状態更新を選んでもできない。 -/
theorem compact_not_preserved (z t : R) (ht : t ≠ 0) (update : R → R) :
    Account.transfer ((s R).toFun z) t ≠ (s R).toFun (update z) := by
  intro h
  apply compact_not_mem_image R z t ht
  rw [h]
  exact (mem_image_iff R _).mpr rfl

/-- 例15.5 の商の語翻訳では振り替えが空語に対応し、実行後に切断で
代表を選ぶと、振り替え前の正規化と一致する。 -/
theorem compact_empty_word (x : R × R) (t : R) :
    (translation R).onEdge (s := .state) (t := .state) (.compact t) = .nil ∧
    Part.map (d R).map.toFun
      ((split R 1 (-1)).step (s := .state) (t := .state) (.compact t) x) =
      Part.map (s R).toFun ((atomic R).run (s := .state) .nil ((q R).toFun x)) := by
  refine ⟨rfl, ?_⟩
  rw [Account.compact_eq]
  exact congrArg Part.some (Account.collect_transfer x t)

/-- 例15.5 の正規化は、例14.8 と同じ翻訳で任意の語を単一台帳上で
実行し切断で戻す変更と一致する。実行可能性は台帳の全域性から従う。 -/
theorem normalized_word {i j : SplitSort R} (w : Quiver.Path i j) (x : R × R) :
    Part.map (d R).map.toFun ((split R 1 (-1)).run w x) =
      Part.map (s R).toFun ((atomic R).run ((translation R).word w) ((q R).toFun x)) := by
  have hx := Account.split_run_dom R w x
  refine Part.eq_of_get_eq_get hx ?_ ?_
  · exact run_dom_forward (Ledger.projection R 1 (-1)) (projection_forward R 1 (-1)) w x hx
  · exact congrArg (s R).toFun
      (run_value (Ledger.projection R 1 (-1)) (projection_forward R 1 (-1)) w x hx)

/-- 例15.5 の単一台帳で実行して戻す変更は、分割台帳のまま compact を空語に
する例14.8 の変更とも、任意の語について一致する。 -/
theorem translated_word {i j : SplitSort R} (w : Quiver.Path i j) (x : R × R) :
    (split R 1 (-1)).run ((Account.collectTranslation R).word w) ((d R).map.toFun x) =
      Part.map (s R).toFun ((atomic R).run ((translation R).word w) ((q R).toFun x)) :=
  (Account.collect_word R w x).symm.trans (normalized_word R w x)

end SHIGURE.Transport.Normalization.LedgerApplication
