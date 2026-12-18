import Formal.SHIGURE.Part5.Transport.ExactNames

/-!
# 構成14.4　原始宣言の対応から第1章の理論射を作る

## Implementation notes

第1章の空の Law 族に対する名前の合成証明を、底射がもつ導出可能性で
任意の必須 Law 族に拡張する。これで許可理論ごとの解釈の代表の選択と
その合成条件を実現方式への新たな入力とする必要がなくなる。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.Vocabulary

variable {I : Type u} {A B C : Vocabulary I}

/-- 必須 Law を保つ原始対応から実際の理論射を得る。 -/
def theoryMap (f : A ⟶ B) : A.P.theory ⟶ B.P.theory :=
  Theory.ofInterpretation (interpretation f.names f.derives)

/-- 導出木を同一視した理論の圏で、恒等の原始対応は恒等射。 -/
theorem theoryMap_id (A : Vocabulary I) : theoryMap (𝟙 A) = 𝟙 A.P.theory := by
  apply (Theory.ofInterpretation_eq_iff _ (Interpretation.identity A.P.theory)).2
  refine Interpretation.Equivalent.of_translation rfl (Translation.Equivalent.of_formula ?_)
  intro Γ p
  have named := (SignatureNames.identity A.P.signature).formulaComparison (T := A.P.theory) p
  rw [SignatureNames.formula_identity] at named
  exact (Derivation.Equivalent.of_derivations named.1 named.2).trans
    (Translation.identityFormula_equivalent (T := A.P.theory) p).symm

/-- 名前の合成で得る理論射は二つの理論射の合成と一致する。 -/
theorem theoryMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    theoryMap (f ≫ g) = theoryMap f ≫ theoryMap g := by
  let i : Interpretation A.P.theory B.P.theory := interpretation f.names f.derives
  let j : Interpretation B.P.theory C.P.theory := interpretation g.names g.derives
  apply (Theory.ofInterpretation_eq_iff _ (j.comp i)).2
  refine Interpretation.Equivalent.of_translation rfl (Translation.Equivalent.of_formula ?_)
  intro Γ p
  have both := (g.names.comp f.names).formulaComparison (T := C.P.theory) p
  have first := f.names.formulaComparison (T := B.P.theory) p
  have translated := j.translate_equivalent (Derivation.Equivalent.of_derivations first.1 first.2)
  have second := g.names.formulaComparison (T := C.P.theory) (f.names.formula p)
  have step := translated.trans (Derivation.Equivalent.of_derivations second.1 second.2)
  have casted := step.castContext (List.map_map (l := Γ)
    (f := f.names.onSort) (g := g.names.onSort))
  rw [← SignatureNames.formula_comp g.names f.names p] at casted
  exact ((Derivation.Equivalent.of_derivations both.1 both.2).trans casted.symm).trans
    (g.names.toTranslation.comp_formula_equivalent (S := A.P.theory)
      (T := B.P.theory) (U := C.P.theory) f.names.toTranslation p).symm

/-- 原始名だけに制限した設定7.1 の許可解釈を得る関手。 -/
def theory (I : Type u) : Vocabulary I ⥤ Theory.{u} where
  obj A := A.P.theory
  map f := theoryMap f
  map_id := theoryMap_id
  map_comp := theoryMap_comp

end SHIGURE.Transport.Exact.Vocabulary
