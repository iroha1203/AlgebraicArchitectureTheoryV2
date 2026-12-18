import Formal.SHIGURE.Part1.NameOnlyComposition
import Formal.SHIGURE.Part1.PositiveTranslation

/-!
# 構成14.4　原始宣言の対応による Law の輸送

## Implementation notes

第1章の名前対応から入力と結論を文字通りに移す。底射には導出の存在だけを要求し、
二つの射の合成に必要な導出を得る箇所で解釈による代入を使う。
-/

universe u
namespace SHIGURE.Transport.Exact
open CategoryTheory

variable {K L M : Signature.{u}} {S T U : Theory.{u}}

/-- 入力文脈の等式で二つの式を送っても同じ Law である。 -/
private theorem retype {Γ Δ : List K.SortType} (h : Γ = Δ) (p q : Formula K Γ) :
    (⟨Δ, p.castContext h, q.castContext h⟩ : Law K) = ⟨Γ,p,q⟩ := by
  cases h
  rfl

/-- 名前の恒等対応は入力も結論も変更しない。 -/
theorem identity_law (l : Law K) : (SignatureNames.identity K).law l = l := by
  rcases l with ⟨Γ,p,q⟩
  rw [SignatureNames.law_eq, SignatureNames.formula_identity, SignatureNames.formula_identity]
  simpa only [Formula.castContext_eq_rename, Renaming.mapSorts_id_eq_castContext] using
    retype (List.map_id Γ).symm p q

/-- 合成した原始名の対応と逐次置換は同じ Law を与える。 -/
theorem comp_law (g : SignatureNames L M) (f : SignatureNames K L) (l : Law K) :
    (g.comp f).law l = g.law (f.law l) := by
  rw [SignatureNames.law_eq, SignatureNames.formula_comp, SignatureNames.formula_comp]
  exact retype (List.map_map (l := l.context) (f := f.onSort) (g := g.onSort))
    (g.formula (f.formula l.input)) (g.formula (f.formula l.conclusion))

/-- 必須 Law の名前置換後の導出。導出木の選択はここでだけ使う。 -/
noncomputable def interpretation (f : SignatureNames S.signature T.signature)
    (h : ∀ i, Nonempty (Derivation T (f.law (S.law i)).input (f.law (S.law i)).conclusion)) :
    Interpretation S T where
  onSort := f.onSort
  translation := f.toTranslation
  total := f.toInterpretation.total
  quantity := f.toInterpretation.quantity
  partialDefined := f.toInterpretation.partialDefined
  definedPartial := f.toInterpretation.definedPartial
  preserves i := .cut (f.formulaComparison (S.law i).input).1
    (.cut (Classical.choice (h i)) (f.formulaComparison (S.law i).conclusion).2)

/-- 第1章の導出への代入で、合成に必要な Law を導出する。 -/
theorem derives_comp (g : SignatureNames T.signature U.signature)
    (f : SignatureNames S.signature T.signature)
    (hg : ∀ j, Nonempty (Derivation U (g.law (T.law j)).input (g.law (T.law j)).conclusion))
    (hf : ∀ i, Nonempty (Derivation T (f.law (S.law i)).input (f.law (S.law i)).conclusion))
    (i : S.LawName) :
    Nonempty (Derivation U ((g.comp f).law (S.law i)).input ((g.comp f).law (S.law i)).conclusion) := by
  rw [comp_law]
  obtain ⟨d⟩ := hf i
  let l := f.law (S.law i)
  exact ⟨.cut (g.formulaComparison l.input).2
    (.cut ((interpretation g hg).translateDerivation d) (g.formulaComparison l.conclusion).1)⟩

end SHIGURE.Transport.Exact
