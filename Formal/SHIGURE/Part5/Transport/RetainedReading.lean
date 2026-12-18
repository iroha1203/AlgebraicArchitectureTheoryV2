import Formal.SHIGURE.Part1.ContextSupports
import Formal.SHIGURE.Part5.Transport.Observation

/-!
# 設定14.1　閉文脈に制限した観測

## Implementation notes

宣言名で制限する Atom と Law は元の型付き入力を保つ。観測写像の入力は
第1部の比較が残す座標に射影する。外部入力もあり得るので、宣言の残る
sort だけを座標とする方法では指定された入力を失う。

翻訳の支持は被覆の各部分で指定された解釈について取る。大域的な解釈と
同値な別の表示が異なる宣言を使うことがあるため、支持は局所表示で確認し、
指定した入力での評価を大域的な翻訳の評価と比較する。
-/

universe u v w x

namespace SHIGURE.Transport

variable {a b : Reading.{u,v,w,x}} {c : ReadingComparison a b}

/-- 設定14.1 の文脈対。残した宣言とその依存閉包を同じ部分で翻訳でき、
翻訳に必要な宣言の依存閉包も対応先の被覆内に収まる。 -/
theorem translation_closure (change : c.ContextChange) (i : a.cover.Index)
    {d : Declaration a.presentation} (kept : d ∈ (change.val.sourcePiece i).declarations) :
    DeclarationContext.closure {d} ≤ change.val.sourcePiece i ∧
      ∀ e ∈ (DeclarationContext.closure {d}).declarations,
        DeclarationContext.closure (Declaration.translatedSupport (change.val.supporting i) e)
          ≤ change.val.targetPiece i := by
  have inside : DeclarationContext.closure {d} ≤ change.val.sourcePiece i :=
    DeclarationContext.closure_le_iff.mpr (Set.singleton_subset_iff.mpr kept)
  refine ⟨inside, fun e he => DeclarationContext.closure_le_iff.mpr ?_⟩
  have member := DeclarationContext.le_iff.mp inside he
  exact fun _ hd => change.val.localSupport i member.1 member.2 hd

namespace Selection

/-- 設定14.1 の制限後の Atom。宣言を残した事実のうち、実際に観測したものを取る。 -/
def retainedFacts (s : Selection a) (change : c.ContextChange) :
    Set (change.val.Facts a.structureData) :=
  {f | f.val ∈ s.facts}

/-- 設定14.1 の制限後の Law 値の指定。元の側と代入を一緒に残す。 -/
def retainedLaws (s : Selection a) (change : c.ContextChange) : Set (LawSample a) :=
  {l | l ∈ s.laws ∧ Declaration.law l.name ∈ change.val.retained.declarations}

/-- 設定14.1 の指定入力を、比較が保持する座標に射影して得る族。 -/
def retainedInputs (s : Selection a) (change : c.ContextChange) :
    Set change.val.SourceObservationValues :=
  {x | ∃ e ∈ s.inputs, (fun i : change.val.observationInputs => e i.val) = x}

/-- 設定14.1 の Atom 制限と状態写像は可換で、各事実の宣言を翻訳する
局所表示はその宣言が依存する入力型や定義域の翻訳も扱える。 -/
theorem map_retained_fact (s : Selection a) (change : c.ContextChange)
    (f : s.retainedFacts change) :
    (change.val.mapFact c.state f.val).val = c.state.mapAtom f.val.val ∧
      ∃ i : a.cover.Index,
        let d := Declaration.ofFact (P := a.presentation) f.val.val
        DeclarationContext.closure {d} ≤ change.val.sourcePiece i ∧
          ∀ e ∈ (DeclarationContext.closure {d}).declarations,
            DeclarationContext.closure (Declaration.translatedSupport (change.val.supporting i) e)
              ≤ change.val.targetPiece i := by
  obtain ⟨i, hi⟩ := a.cover.covers (s.declared f.val.val f.property)
  exact ⟨congrFun (change.val.mapFact_forget c.state) f.val,
    i, translation_closure change i ⟨f.val.property, hi⟩⟩

/-- 設定14.1 の Law 制限。指定した側の真偽を読む同じ部分に、登録した
係数式を含む Law の支持と、前件・結論双方の翻訳の支持が入る。 -/
theorem retained_law_support (s : Selection a) (change : c.ContextChange)
    (l : s.retainedLaws change) :
    ∃ i : a.cover.Index,
      Declaration.law l.val.name ∈ (change.val.sourcePiece i).declarations ∧
      Declaration.declaredLawSupport l.val.name ⊆ (change.val.sourcePiece i).declarations ∧
      ∀ side : LawSide,
        let p := LawSide.formula (a.presentation.laws.statement l.val.name) side
        Declaration.formulaSupport p ⊆ (change.val.sourcePiece i).declarations ∧
          Declaration.formulaSupport ((change.val.supporting i).translation.formula p) ⊆
            (change.val.targetPiece i).declarations := by
  obtain ⟨i, hi⟩ := a.cover.covers (s.named l.val l.property.1)
  have kept : Declaration.law l.val.name ∈ (change.val.sourcePiece i).declarations :=
    ⟨l.property.2, hi⟩
  refine ⟨i, kept, Declaration.declaredLawSupport_subset_of_mem kept, ?_⟩
  intro side p
  have body := Declaration.lawBody_subset_of_mem kept
  have supported : Declaration.formulaSupport p ⊆ (change.val.sourcePiece i).declarations := by
    cases side with
    | input => exact (Declaration.formulaSupport_input_subset_lawBody _).trans body
    | conclusion => exact (Declaration.formulaSupport_conclusion_subset_lawBody _).trans body
  exact ⟨supported, change.val.local_formula_support i p supported⟩

/-- 設定14.1 の指定した Law 値の輸送。閉文脈で成立した式は同じ入力の像で
成立し、翻訳先での局所評価と大域評価は同値になる。 -/
theorem read_retained_law (s : Selection a) (change : c.ContextChange)
    (l : s.retainedLaws change) :
    let p := LawSide.formula (a.presentation.laws.statement l.val.name) l.val.side
    ∃ (i : a.cover.Index)
      (_ : Declaration.law l.val.name ∈ (change.val.sourcePiece i).declarations)
      (h : Declaration.formulaSupport p ⊆ (change.val.sourcePiece i).declarations),
      let localValue := (RestrictedEvaluation.restrict (change.val.targetPiece i)
        b.structureData).holds ((change.val.supporting i).translation.formula p)
          (change.val.local_formula_support i p h)
          ((change.val.equivalent i).retype (c.interpretation.mapStates c.state l.val.args))
      ((RestrictedEvaluation.restrict (change.val.sourcePiece i) a.structureData).holds
        p h l.val.args → localValue) ∧
      (localValue ↔ (c.interpretation.translation.formula p).Holds b.structureData
        (c.interpretation.mapStates c.state l.val.args)) := by
  intro p
  obtain ⟨i, kept, _, sides⟩ := s.retained_law_support change l
  have h := (sides l.val.side).1
  exact ⟨i, kept, h, c.transport_restricted_formula change i p h l.val.args,
    (c.restricted_evaluation_commutes change i p h l.val.args).trans
      (c.interpretation.pullback_formula_iff _ c.targetModel p _)⟩

/-- 設定14.1 の可換式を制限した指定入力の族で評価する。射影で複数の入力が
一致する場合にも、それを延長するどの大域入力からも同じ値を得る。 -/
theorem read_retained_inputs (s : Selection a) (change : c.ContextChange) :
    ∃ (left : change.val.SourceObservationValues → a.observation.Output)
      (right : change.val.TargetObservationValues c.contexts → b.observation.Output),
      a.observation.RespectsRestriction change.val.observationInputs left ∧
      b.observation.RespectsRestriction (change.val.targetObservationInputs c.contexts) right ∧
      ∀ x ∈ s.retainedInputs change,
        right (change.val.mapObservationInputs c.contexts c.state.onSort x) = c.value (left x) ∧
        (∃ e ∈ s.inputs, (fun i : change.val.observationInputs => e i.val) = x ∧
          left x = a.observation.read e) ∧
        ∀ e : a.observation.product.Values a.structureData.carrier,
          (fun i : change.val.observationInputs => e i.val) = x →
          right (change.val.mapObservationInputs c.contexts c.state.onSort x) =
            c.value (a.observation.read e) := by
  obtain ⟨left, right, hl, hr, square, _⟩ := c.observation_square_on_retained change
  refine ⟨left, right, hl, hr, fun x hx => ⟨square x, ?_, ?_⟩⟩
  · obtain ⟨e, he, rfl⟩ := hx
    exact ⟨e, he, rfl, hl.1 e⟩
  · intro e same
    exact (square x).trans (congrArg c.value ((congrArg left same.symm).trans (hl.1 e)))

end Selection
end SHIGURE.Transport
