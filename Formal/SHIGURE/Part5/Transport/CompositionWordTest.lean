import Formal.SHIGURE.Part5.Transport.CompositionWords
import Formal.SHIGURE.Part5.Transport.LedgerWords

/-!
# 定理14.10　例14.8 の分割台帳での代入

## Implementation notes

上段に恒等変更を二つ、下段に例14.8 の内部表示変更を二つ並べる。
縦の読み取りは左から恒等、内部表示変更、内部表示変更とする。
右端の翻訳だけを恒等に替えると、一回の振り替えを表す語の長さで区別できる。
-/

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.SemanticChanges.Ledger
    SHIGURE.Transport.Account

namespace SHIGURE.Transport.Composition.LedgerTest

/-- 例14.8 の整数台帳の状態も翻訳も変えない変更。 -/
def stay : StateMap (WordTranslation.identity (SplitSort ℤ))
    (split ℤ 1 (-1)) (split ℤ 1 (-1)) where
  mapState _ := id

local notation "I" => WordTranslation.identity (SplitSort ℤ)
local notation "H" => collectTranslation ℤ

/-- 設定14.9 の第二段の生成辺の式。振り替えに対しては両経路が空語になる。 -/
theorem second_edge {s t : SplitSort ℤ} (e : s ⟶ t) :
    HEq ((H).word ((I).onEdge e)) ((H).word ((H).onEdge e)) := by
  cases e <;> rfl

/-- 定理14.10 の語の式を例14.8 の任意の操作列で確認する。 -/
theorem words {s t : SplitSort ℤ} (w : Quiver.Path s t) :
    (H).word (((I).comp I).word w) = ((H).comp H).word ((I).word w) := by
  exact eq_of_heq (word_pasting I H I H (fun _ => rfl) (fun _ => HEq.rfl)
    I H H (fun _ => rfl) second_edge w)

/-- 定理14.10 の状態写像の式。例14.8 の冪等性で第二段の状態の可換式を示す。 -/
theorem states :
    HEq ((stay.comp stay).comp (collectMap ℤ))
      (stay.comp ((collectMap ℤ).comp (collectMap ℤ))) := by
  exact state_pasting I H I H (fun _ => rfl) (fun _ => HEq.rfl)
    I H H (fun _ => rfl) second_edge
    stay (collectMap ℤ) stay (collectMap ℤ) stay (collectMap ℤ) (collectMap ℤ)
    (fun _ _ => HEq.rfl) (fun _ x => heq_of_eq (Account.idempotent x).symm)

/-- 右端で振り替えを残すと、二段の合成の語は一致しない。 -/
theorem keeping_compact :
    let w : Quiver.Path (SplitSort.state (R := ℤ)) SplitSort.state :=
      (.nil : Quiver.Path (SplitSort.state (R := ℤ)) SplitSort.state).cons
        (SplitOperation.compact 1)
    (I).word (((I).comp I).word w) ≠ ((H).comp H).word ((I).word w) := by
  intro w eq
  have h : 1 = 0 := congrArg Quiver.Path.length eq
  exact Nat.one_ne_zero h

end SHIGURE.Transport.Composition.LedgerTest
