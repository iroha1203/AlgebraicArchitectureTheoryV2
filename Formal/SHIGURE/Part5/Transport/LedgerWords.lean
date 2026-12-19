import Formal.SHIGURE.Part5.Transport.LedgerOperations

/-!
# 例14.8　分割台帳の内部表示変更と語翻訳

## Implementation notes

内部表示をまとめた後も状態は二成分を持つため、変更の行き先を第7章の
`split R 1 (-1)` とする。単一台帳への `translation` はその後の射影で使う。
`compact` を実行しないことを語そのものに記録するため、生成辺の恒等翻訳では
`collect` を扱わず、空語を許す定理7.2の翻訳を使う。各辺が全域なので、
語の作用は定義域の証明を引数に取らず、部分値の等式として述べられる。
-/

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.SemanticChanges.Ledger

universe u

namespace SHIGURE.Transport.Account

variable (R : Type u)

/-- 例14.8の内部表示変更で使う語翻訳。辺の名前の処理には環演算を使わない。 -/
def collectTranslation : WordTranslation (SplitSort R) (SplitSort R) where
  onSort _ := SplitSort.state
  onEdge e := match e with
    | .apply a => (.nil : Quiver.Path (SplitSort.state (R := R)) SplitSort.state).cons
        (SplitOperation.apply a)
    | .compact _ => .nil

/-- 例14.8の入金に対する翻訳規則。任意の入金額を同じ一辺の引数として残す。 -/
theorem collectTranslation_apply (a : R) :
    (collectTranslation R).onEdge (s := .state) (t := .state) (.apply a) =
      (.nil : Quiver.Path (SplitSort.state (R := R)) SplitSort.state).cons
        (SplitOperation.apply a) := rfl

/-- 例14.8の振り替えに対する翻訳規則。振替額にかかわらず空語になる。 -/
theorem collectTranslation_compact (a : R) :
    (collectTranslation R).onEdge (s := .state) (t := .state) (.compact a) = .nil := rfl

/-- 例14.8で内部表示を替えてから単一台帳へ移る翻訳は、どの語でも例7.3の直接の翻訳に一致する。 -/
theorem translation_collect_word {s t : SplitSort R} (w : Quiver.Path s t) :
    (translation R).word ((collectTranslation R).word w) = (translation R).word w := by
  induction w with
  | nil => rfl
  | cons w e ih =>
      change (translation R).word (((collectTranslation R).word w).comp
        ((collectTranslation R).onEdge e)) =
          ((translation R).word w).comp ((translation R).onEdge e)
      rw [WordTranslation.word_comp, ih]
      cases e <;> rfl

variable [CommRing R]

/-- 例14.8の可換環上の写像 `h` を、振り替えを消す翻訳に沿う状態写像として与える。 -/
def collectMap : StateMap (collectTranslation R) (split R 1 (-1)) (split R 1 (-1)) where
  mapState _ := collect

/-- 例14.8の状態写像の計算規則。二成分の和を第一成分に移す。 -/
theorem collectMap_apply (s : SplitSort R) (x : R × R) :
    (collectMap R).mapState s x = collect x := rfl

/-- 例14.8の全生成辺で定理7.2の前向き保存が成り立つ。可換環の入金と振り替えの式を使う。 -/
theorem collect_forward : ForwardSimulation (collectMap R) := by
  intro s t e x hx
  cases e with
  | apply a =>
      refine ⟨⟨True.intro, True.intro⟩, ?_⟩
      exact (congrArg collect (Part.some_injective (apply_eq x a))).trans
        ((collect_deposit x a).trans (Part.some_injective (apply_eq (collect x) a)).symm)
  | compact a =>
      refine ⟨True.intro, ?_⟩
      exact (congrArg collect (Part.some_injective (compact_eq x a))).trans (collect_transfer x a)

/-- 例14.8の分割台帳では、可換環上の二つの操作が全域なので任意の語が実行できる。 -/
theorem split_run_dom {s t : SplitSort R} (w : Quiver.Path s t) (x : R × R) :
    ((split R 1 (-1)).run w x).Dom := by
  induction w with
  | nil => exact True.intro
  | cons _ _ ih => exact ⟨ih, True.intro⟩

/-- 例14.8の語翻訳の主張。定理7.2により任意の語の実行が内部表示の変更と可換になる。 -/
theorem collect_word {s t : SplitSort R} (w : Quiver.Path s t) (x : R × R) :
    Part.map collect ((split R 1 (-1)).run w x) =
      (split R 1 (-1)).run ((collectTranslation R).word w) (collect x) := by
  have hx := split_run_dom R w x
  refine Part.eq_of_get_eq_get ?_ ?_ ?_
  · exact hx
  · exact run_dom_forward (collectMap R) (collect_forward R) w x hx
  · exact run_value (collectMap R) (collect_forward R) w x hx

/-- 例14.8の `qh = q` を、例7.3の射影と内部表示の状態写像の合成で実現する。 -/
theorem projection_collect (s : SplitSort R) (x : R × R) :
    ((collectMap R).comp (projection R 1 (-1))).mapState s x =
      (projection R 1 (-1)).mapState s x := read_collect x

/-- 例14.8で任意の語の実行後に読む公開量は、単一台帳への直接の翻訳による実行値に一致する。 -/
theorem projection_collect_word {s t : SplitSort R} (w : Quiver.Path s t) (x : R × R) :
    Part.map (splitRead R) ((split R 1 (-1)).run ((collectTranslation R).word w) (collect x)) =
      (atomic R).run ((translation R).word w) (splitRead R x) := by
  rw [← translation_collect_word R w, ← read_collect x]
  have hy := split_run_dom R ((collectTranslation R).word w) (collect x)
  refine Part.eq_of_get_eq_get ?_ ?_ ?_
  · exact hy
  · exact run_dom_forward (projection R 1 (-1)) (projection_forward R 1 (-1))
      ((collectTranslation R).word w) (collect x) hy
  · exact run_value (projection R 1 (-1)) (projection_forward R 1 (-1))
      ((collectTranslation R).word w) (collect x) hy

end SHIGURE.Transport.Account
