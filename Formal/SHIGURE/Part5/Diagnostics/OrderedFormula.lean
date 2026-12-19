import Formal.SHIGURE.Part5.Diagnostics.OrderedInputs

/-!
# 構成16.2a　完全な名前替えによる正の式の宣言支持の移送

## Implementation notes

定理14.5 が扱う正の式について、構成16.2a の Source のwitnessを読むのに必要な宣言を追う。
式中の原始名と束縛 sort は構文に沿って運び、自由文脈には `move_sorts` を適用する。
原子で実際に使う変数だけを集めると、未使用の入力位置の sort が抜けるためである。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact
universe u
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {A B : Vocabulary I}

/-- 構成16.2a の `move_formulaSupport` 用補題。構成14.4 の語彙の同型に沿って、
正の式が直接参照する原始宣言と存在量化の束縛 sort を移す。 -/
private theorem move_formula (n : A ≅ B) {Γ : List A.P.signature.SortType}
    (p : Formula A.P.signature Γ) :
    Exact.declarations n '' Declaration.formula (P := A.P) p =
      Declaration.formula (P := B.P) (n.hom.names.formula p) := by
  induction p with
  | atom a =>
    rw [Declaration.formula_atom]
    cases a with
    | eq => exact Set.image_empty _
    | rel => exact Set.image_singleton
    | domain => exact Set.image_singleton
    | graph op => cases op <;> exact Set.image_singleton
  | truth | falsehood => exact Set.image_empty _
  | conj p q hp hq =>
    rw [Declaration.formula_conj, Set.image_union, hp, hq]
    rfl
  | disj p q hp hq =>
    rw [Declaration.formula_disj, Set.image_union, hp, hq]
    rfl
  | ex p hp =>
    rw [Declaration.formula_ex, Set.image_union, Set.image_singleton, hp]
    rfl

/-- 構成16.2a の宣言支持を計算する API 補題。構成14.4 の完全な名前替えの語彙成分
だけから、定理14.5 の正の式に対し、自由文脈を含む定義3.1 の支持の像を求める。 -/
theorem move_formulaSupport (n : A ≅ B) {Γ : List A.P.signature.SortType}
    (p : Formula A.P.signature Γ) :
    Exact.declarations n '' Declaration.formulaSupport (P := A.P) p =
      Declaration.formulaSupport (P := B.P) (n.hom.names.formula p) := by
  rw [Declaration.formulaSupport_eq, Declaration.formulaSupport_eq, Set.image_union,
    move_sorts, move_formula]

end SHIGURE.Diagnostic.Refinement
