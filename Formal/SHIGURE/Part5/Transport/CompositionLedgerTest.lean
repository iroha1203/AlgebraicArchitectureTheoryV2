import Formal.SHIGURE.Part5.Transport.CompositionLedger
import Formal.SHIGURE.Part5.Transport.LedgerExample

/-!
# 定理14.10　二段の台帳での合成の検査

## Implementation notes

二つの異なる証人を反転しても記録の意味は共通である。
合成後に表示される実際の意味射で振り替えの翻訳と状態を計算する。
-/

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.SemanticChanges.Ledger
    SHIGURE.ConstrainedChanges SHIGURE.Transport.Account SHIGURE.Transport.Solution
    SHIGURE.Transport.Solution.BitRules
noncomputable section
namespace SHIGURE.Transport.Composition.LedgerTest

/-- 読み取り後の二段の合成記録。 -/
abbrev joined := ((both _ _ endpointIso ⋙ multiply _).obj pair)

/-- 合成後に表示される意味射。 -/
abbrev result : Machine.Simulation ledger ledger := joined.snd.of.hom

/-- 先に合成してから輸送しても両段階の記録への比較は恒等。 -/
theorem comparison_records :
    ((comparison _ _ endpointIso).hom.app pair).fst = 𝟙 joined.fst :=
  compatible_pair (reading Bool.not) (𝟭 _) square .source ⟨ledger⟩ flips
    (fun {_} _ => Set.mem_univ _) pair

/-- 証人の組は反転後の第二段階、第一段階の順で、評価値とも整合する。 -/
theorem retained :
    ordered (rules id) joined =
      ((Discrete.mk false,Discrete.mk false),(Discrete.mk true,Discrete.mk true)) ∧
    joined.fst.snd.snd.as.val = false ∧ joined.fst.fst.snd.as.val = true :=
  ⟨rfl,rfl,rfl⟩

/-- 順序を逆にすると、同じ意味射でも証人は違う。 -/
theorem reversed :
    ordered (rules id) joined ≠
      ((Discrete.mk true,Discrete.mk true),(Discrete.mk false,Discrete.mk false)) :=
  fun e => Bool.false_ne_true
    (congrArg (fun x : (Discrete Bool × Discrete Bool) × (Discrete Bool × Discrete Bool) =>
      x.1.1.as) e)

/-- 振り替えは二段の代入の後も空語。 -/
theorem compact_word :
    result.translation.onEdge (s := SplitSort.state) (t := SplitSort.state)
      (SplitOperation.compact 1) = .nil := rfl

/-- 二段の状態写像に冪等性を適用する。 -/
theorem state (x : ℤ × ℤ) :
    result.state.mapState SplitSort.state x = collect x :=
  Account.idempotent x

/-- 翻訳だけを恒等に戻した状態写像はこの圏の射にならない。 -/
theorem no_unchanged :
    ¬ ∃ f : Machine.Simulation ledger ledger,
      f.translation = WordTranslation.identity ledger.sort ∧ HEq f.state Account.Test.unchanged := by
  rintro ⟨⟨τ,h,forward⟩,words,e⟩
  change τ = WordTranslation.identity ledger.sort at words
  subst τ
  have eq : h = Account.Test.unchanged := eq_of_heq e
  exact Account.Test.translation_matters.2 (eq ▸ forward)

end SHIGURE.Transport.Composition.LedgerTest
