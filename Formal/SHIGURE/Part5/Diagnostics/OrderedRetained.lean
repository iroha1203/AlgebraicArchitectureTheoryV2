import Formal.SHIGURE.Part5.Diagnostics.OrderedPair
import Formal.SHIGURE.Part5.Transport.RetainedReading
import Formal.SHIGURE.Part5.Transport.AtomGraph

/-!
# 構成16.2a　設定14.1 の制限・観測の射から得る比較

## Implementation notes

Source の各位置で入力組、値グラフや関係の事実、明示した存在witnessを有限列で
記録する。各列は空でもよく、同じ宣言への異なる代入や反復も区別する。
観測に外部入力を使う場合は、その値を組に残し、宣言文脈内にある sort だけを
宣言支持に加える。制限時の座標の選択は第1章の `observationInputs` に従う。
一般の状態写像は正の式の成立を保存するが真偽の反映を要求されないため、
命題16.2 の共通のラベルには元の入力で評価した Law の値を使う。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.DeclarationContext
universe u v w x y
noncomputable section
namespace SHIGURE.Diagnostic.Refinement.Retained

variable {a b : Reading.{u,v,w,x}} (c : ReadingComparison a b) (s : Selection a)
  (change : c.ContextChange)

/-- 設定14.1 で記録するwitness。入力文脈・式・代入を保ち、witnessの値を選び直さずに運ぶ。 -/
abbrev Evidence (a : Reading.{u,v,w,x}) :=
  Σ (Γ : List a.presentation.signature.SortType) (t : a.presentation.signature.SortType)
    (p : Formula a.presentation.signature (t :: Γ)) (e : Assignment a.structureData.carrier Γ),
    Witness a.structureData p e

/-- 設定14.1 の `sendWitness` を各記録に適用して得る翻訳後のwitness。 -/
def translate (d : Evidence a) : Evidence b :=
  ⟨_, _, _, _, sendWitness c d.2.2.2.2⟩

/-- 設定14.1 のwitnessの API。翻訳先の組の先頭には元のwitnessの状態像が入る。 -/
theorem translate_value (d : Evidence a) :
    (translate c d).2.2.2.2.value = c.state.onSort d.2.1 d.2.2.2.2.value := rfl

/-- 構成16.2a の原始記録。入力組の型だけを変えて設定14.1 の制限前後を扱う。 -/
abbrev Row (s : Selection a) (X : Type u) := List X × List ↥s.facts × List (Evidence a)

/-- 設定14.1 の入力組の射影。保持された外部座標を含む。 -/
def restrictInput (e : s.inputs) : change.val.SourceObservationValues := fun i => e.val i.val

/-- 設定14.1 の制限において宣言と式の支持を残せる事実・witnessを選ぶ。
入力組は後で座標ごとに射影する。 -/
def select (r : Row s ↥s.inputs) : Row s ↥s.inputs := by
  classical
  exact (r.1, r.2.1.filter fun f => decide
    (Declaration.ofFact f.val ∈ change.val.retained.declarations),
    r.2.2.filter fun d => decide
      (Declaration.formulaSupport d.2.2.1 ⊆ change.val.retained.declarations))

/-- 設定14.1 の文脈変更で指定された座標への射影と宣言の制限を同時に行う。 -/
def restrictRow (r : Row s ↥s.inputs) : Row s change.val.SourceObservationValues :=
  (r.1.map (restrictInput c s change), (select c s change r).2)

/-- 設定14.1 の制限で残る事実の判定。選んだ記録内の出現と宣言の保持をともに調べる。 -/
theorem mem_restrict_facts (r : Row s ↥s.inputs) (f : s.facts) :
    f ∈ (restrictRow c s change r).2.1 ↔
      f ∈ r.2.1 ∧ Declaration.ofFact f.val ∈ change.val.retained.declarations := by
  classical
  simp only [restrictRow, select, List.mem_filter, decide_eq_true_eq]

/-- 設定14.1 の `map_retained_fact` との接続。制限後に実際に現れる各事実の
宣言を、その翻訳の由来と同じ被覆元で読める。 -/
theorem retained_origin (r : Row s ↥s.inputs) (f : s.facts)
    (hf : f ∈ (restrictRow c s change r).2.1) :
    ∃ i : a.cover.Index, closure {(readAtom c s f).declaration (P := a.presentation)} ≤
      change.val.sourcePiece i := by
  have kept := ((mem_restrict_facts c s change r f).mp hf).2
  obtain ⟨i, hi, _⟩ := (s.map_retained_fact change ⟨⟨f.val, kept⟩, f.property⟩).2
  rw [readAtom_declaration]
  exact ⟨i, hi⟩

/-- 設定14.1 の制限で残る存在witnessの判定。式の本体と入力型の宣言支持を使う。 -/
theorem mem_restrict_evidence (r : Row s ↥s.inputs) (d : Evidence a) :
    d ∈ (restrictRow c s change r).2.2 ↔
      d ∈ r.2.2 ∧ Declaration.formulaContext d.2.2.1 ≤ change.val.retained := by
  classical
  simp only [restrictRow, select, List.mem_filter, decide_eq_true_eq,
    Declaration.formulaContext_le_iff]

/-- 設定14.1 の観測の射。入力組の読み出しと併せ、事実は翻訳項のグラフや関係へ、
witnessは対応する式のwitnessへ写す。 -/
def observeWith {X : Type u} (f : X → b.observation.Output) (r : Row s X) :=
  (r.1.map f, r.2.1.map (readAtom c s), r.2.2.map (translate c))

/-- 設定14.1 の値域変更を指定した原始観測に適用する。 -/
def observe := observeWith c s (fun e : s.inputs => c.value (a.observation.read e.val))

/-- 設定14.1 の可換式により、状態写像の後で観測しても同じ記録になる。 -/
theorem observe_eq :
    observe c s = observeWith c s (fun e : s.inputs =>
      b.observation.read (c.contexts.mapValues c.state.onSort e.val)) :=
  congrArg (observeWith c s) (funext fun e => (c.commutes e.val).symm)

/-- 構成16.2a の原始観測の分解。設定14.1 の制限後の入力は延長を選ぶ必要がなく、
`read_retained_inputs` が与える観測が、指定した全ての記録上で元の観測に一致する。 -/
theorem restricted_read :
    ∃ right : change.val.TargetObservationValues c.contexts → b.observation.Output,
      b.observation.RespectsRestriction (change.val.targetObservationInputs c.contexts) right ∧
      observe c s ∘ select c s change =
        observeWith c s (right ∘ change.val.mapObservationInputs c.contexts c.state.onSort) ∘
          restrictRow c s change := by
  obtain ⟨_, right, _, hr, h⟩ := s.read_retained_inputs change
  refine ⟨right, hr, funext fun r => Prod.ext ?_ rfl⟩
  change r.1.map _ = (r.1.map (restrictInput c s change)).map _
  rw [List.map_map]
  refine congrArg (fun f => r.1.map f) (funext fun e => ?_)
  exact ((h _ ⟨e.val, e.property, rfl⟩).2.2 e.val rfl).symm

variable {S L : Type y} (rows : S → Row s ↥s.inputs) (laws : L → S → ↥s.laws)

/-- 定義16.1 の評価族。設定14.1 で選んだ Law の名前・側・型付き代入を全て使う。 -/
def sampleData : ReadingData S L (fun _ => Prop) where
  Expr _ := S → ↥s.laws
  expr := laws
  eval _ l z :=
    let t := (l z).val
    (LawSide.formula (a.presentation.laws.statement t.name) t.side).Holds
      a.structureData t.args

/-- 構成16.2a の共通評価と設定14.1 の翻訳の関係。選んだ式が成立すれば像でも成立する。 -/
theorem sample_preserved (l : L) (z : S) :
    let t := (laws l z).val
    let p := LawSide.formula (a.presentation.laws.statement t.name) t.side
    (sampleData s laws).value l z →
      (c.interpretation.translation.formula p).Holds b.structureData
        (c.interpretation.mapStates c.state t.args) :=
  read_law c s (laws l z)

/-- 構成16.2a の原始参照。設定14.1 の読み出しを使うときは操作名と文脈内の
入力 sort を加える。Law 入力を含む依存閉包は `bits` で取る。 -/
def refs (z : S) : Set (Declaration a.presentation) :=
  {d | (∃ l, d = .law (laws l z).val.name) ∨
    (∃ f ∈ (rows z).2.1, d = Declaration.ofFact f.val) ∨
    (∃ t ∈ (rows z).2.2, d ∈ Declaration.formulaSupport t.2.2.1) ∨
    ((rows z).1 ≠ [] ∧
      ((∃ f, a.observation.symbol = some f ∧ d = Declaration.ofOperation f.operation) ∨
        (d ∈ a.context.declarations ∧ ∃ i, d = .sort (a.observation.product.sort i))))}

/-- 構成16.2a の宣言支持は設定14.1 の翻訳後の事実の由来と、選んだ Law の
登録済み支持の全体を含む。被覆元への包含には第1章の閉性を用いる。 -/
theorem support (z : S) :
    let J := (closure (refs s rows laws z)).declarations
    (∀ f ∈ (rows z).2.1, (readAtom c s f).declaration (P := a.presentation) ∈ J) ∧
    (∀ l, Declaration.declaredLawSupport (laws l z).val.name ⊆ J) := by
  intro J
  have inc : refs s rows laws z ⊆ J := closure_le_iff.mp le_rfl
  refine ⟨fun f hf => ?_, fun l => Declaration.declaredLawSupport_subset_of_mem ?_⟩
  · rw [readAtom_declaration]
    exact inc (Or.inr (Or.inl ⟨f, hf, rfl⟩))
  · exact inc (Or.inl ⟨l, rfl⟩)

/-- 構成16.2a の宣言支持が設定14.1 の制限に収まる Source では、共通の Law 評価を
実際の局所評価から復元できる。式の支持と該当する部分は `read_retained_law` が与える。 -/
theorem sample_local (l : L) (z : S)
    (h : closure (refs s rows laws z) ≤ change.val.retained) :
    let t := (laws l z).val
    let p := LawSide.formula (a.presentation.laws.statement t.name) t.side
    ∃ (i : a.cover.Index) (hp : Declaration.formulaSupport p ⊆
        (change.val.sourcePiece i).declarations),
      (sampleData s laws).value l z ↔
        (RestrictedEvaluation.restrict (change.val.sourcePiece i) a.structureData).holds
          p hp t.args := by
  intro t p
  have kept : Declaration.law t.name ∈ change.val.retained.declarations :=
    closure_le_iff.mp h (Or.inl ⟨l, rfl⟩)
  obtain ⟨i, _, hp, _⟩ := s.read_retained_law change ⟨t, (laws l z).property, kept⟩
  exact ⟨i, hp, (RestrictedEvaluation.restrict_holds_iff _ _ p hp t.args).symm⟩

variable [Finite S] [Finite L] {U : DeclarationContext a.presentation}
  (C F : DeclarationCover U) [LinearOrder C.Index] [Finite C.Index]
  [LinearOrder F.Index] [Finite F.Index] (j : F.Index → C.Index) (hj : Monotone j)
  (sub : ∀ i, F.piece i ≤ C.piece (j i)) (Λ : Type*) [CommRing Λ]

/-- 構成16.2a の有限細分と設定14.1 の宣言・入力の制限から得るコチェイン写像。
共通評価は指定した Law の値、所属列の参照は同じ原始記録から計算する。 -/
def restrictionComparison :=
  comparePair (sampleData s laws) rows (restrictRow c s change) C F (refs s rows laws)
    j hj sub Λ

/-- 構成16.2a の有限細分と設定14.1 の観測の射から得るコチェイン写像。
`observe_eq` により、状態の像で観測する表示にも使える。 -/
def observationComparison :=
  comparePair (sampleData s laws) rows (observe c s) C F (refs s rows laws) j hj sub Λ

/-- 構成16.2a の比較が設定14.1 の制限後の観測からも得られる。
二つの実現像の型は原始観測の表示に依存するため、`restricted_read` から得た
関数の等式で同定して比較射の一致を示す。 -/
theorem restricted_comparison :
    ∃ right : change.val.TargetObservationValues c.contexts → b.observation.Output,
      b.observation.RespectsRestriction (change.val.targetObservationInputs c.contexts) right ∧
      let localRead := right ∘ change.val.mapObservationInputs c.contexts c.state.onSort
      observe c s ∘ select c s change = observeWith c s localRead ∘ restrictRow c s change ∧
      HEq (comparePair (sampleData s laws) rows (observe c s ∘ select c s change)
        C F (refs s rows laws) j hj sub Λ)
        (comparePair (sampleData s laws) rows
          (observeWith c s localRead ∘ restrictRow c s change) C F (refs s rows laws)
          j hj sub Λ) := by
  obtain ⟨right, hr, eq⟩ := restricted_read c s change
  refine ⟨right, hr, eq, ?_⟩
  rw [eq]

end SHIGURE.Diagnostic.Refinement.Retained
