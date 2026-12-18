import Formal.SHIGURE.Part5.Transport.Observation

/-!
# 設定14.1　翻訳項の値グラフと原始操作の出現

## Implementation notes

翻訳先の組を第1部の `Assignment` に取り、観測した操作の名前には翻訳元の
`Operation` を残す。異なる名前が同じ項へ移ることも、一つの操作が複数の
操作の合成へ移ることもあるため、翻訳先の原始宣言一つを選ぶ方法は使えない。
全域操作・部分操作・量の値は、いずれも翻訳項全体の `Term.graph` で読む。

項内の出現は、引数の位置と束縛の各枝を記録する構文木上の経路で表す。
宣言の支持集合では同じ操作の反復が一つにまとまる。各出現の入力と値の存在は
項の厳格な評価から従い、reading が指定した入力と値は項全体の観測に残る。
-/

universe u v w x

namespace SHIGURE.Transport

variable {S T : Theory.{u}}

/-- 設定14.1の Atom の翻訳。関係と定義域には解釈が指定した正の式を用いる。 -/
inductive TranslatedAtom (i : Interpretation S T) (B : Structure T.signature) : Type u
  /-- 読み取った状態を翻訳後の sort で記録する。 -/
  | state (s : S.signature.SortType) : B.carrier (i.onSort s) → TranslatedAtom i B
  /-- 宣言の翻訳項のグラフ上にある入力と出力。 -/
  | graph (op : Operation S.signature)
      (xs : Assignment B.carrier (op.arity.inputs.map i.onSort))
      (y : B.carrier (i.onSort op.arity.output)) :
      (i.translation.operation op).graph.Holds B (Assignment.cons y xs) → TranslatedAtom i B
  /-- 関係の成立を観測した組。 -/
  | relation (r : S.signature.Rel)
      (xs : Assignment B.carrier ((S.signature.relInputs r).map i.onSort)) :
      (i.translation.relation r).Holds B xs → TranslatedAtom i B
  /-- 部分操作の指定定義域に属する組。 -/
  | partialDomain (p : S.signature.Partial)
      (xs : Assignment B.carrier ((S.signature.partialArity p).inputs.map i.onSort)) :
      (i.translation.partialDomain p).Holds B xs → TranslatedAtom i B

variable {A : Structure S.signature} {B : Structure T.signature}

/-- 定理14.2の Atom 観測。設定14.1の状態写像は入力・出力を合わせて
翻訳項のグラフへ送る。引き戻しとの同定には第1部の定理2.4を使う。 -/
theorem translated_graph (i : Interpretation S T) {model : T.Holds B}
    (h : StructureMap A (i.pullbackStructure B model)) (op : Operation S.signature)
    (xs : Assignment A.carrier op.arity.inputs) (y : A.carrier op.arity.output)
    (hy : A.Graph op xs y) :
    (i.translation.operation op).graph.Holds B
      (Assignment.cons (h.onSort _ y) (i.mapStates h xs)) := by
  rw [Term.holds_graph_iff, Term.mem_eval_iff]
  exact (i.pullback_graph_iff B model op _ _).mp (h.map_graph op xs y hy)

/-- 設定14.1の部分操作のグラフから指定定義域の観測を復元する API。
解釈に含まれる定義可能性から定義域への導出を使う。 -/
theorem translated_domain_of_graph (i : Interpretation S T) (model : T.Holds B)
    (p : S.signature.Partial)
    (xs : Assignment B.carrier ((S.signature.partialArity p).inputs.map i.onSort))
    (y : B.carrier (i.onSort (S.signature.partialArity p).output))
    (hy : (i.translation.operation (.partialOp p)).graph.Holds B (Assignment.cons y xs)) :
    (i.translation.partialDomain p).Holds B xs := by
  apply (i.definedPartial p).sound B model xs
  rw [Term.defined_eq_ex_graph, Formula.holds_ex]
  exact ⟨y, hy⟩

/-- 設定14.1の状態写像による第1部の評価 Atom の輸送。
部分操作の値を送る際には観測された入力の定義域への所属を使う。 -/
def mapEvaluationAtom (i : Interpretation S T) {model : T.Holds B}
    (h : StructureMap A (i.pullbackStructure B model)) : EvaluationAtom A → TranslatedAtom i B
  | .state s z => .state s (h.onSort s z)
  | .total f xs y hy =>
    .graph (.total f) (i.mapStates h xs) (h.onSort _ y)
      (translated_graph i h (.total f) xs y ((A.graph_total_iff f xs y).mpr hy))
  | .relation r xs hx =>
    .relation r (i.mapStates h xs)
      ((i.pullback_relation_iff B model r _).mp (h.relation_mem r xs hx))
  | .partialDomain p xs hx =>
    .partialDomain p (i.mapStates h xs)
      ((i.pullback_partialDomain_iff B model p _).mp (h.partial_mem p xs hx))
  | .partialGraph p xs y hy =>
    .graph (.partialOp p) (i.mapStates h xs.val) (h.onSort _ y)
      (translated_graph i h (.partialOp p) xs.val y
        ((A.graph_partial_iff p xs.val y).mpr ⟨xs.property, hy⟩))
  | .quantity q xs y hy =>
    .graph (.quantity q) (i.mapStates h xs) (h.onSort _ y)
      (translated_graph i h (.quantity q) xs y ((A.graph_quantity_iff q xs y).mpr hy))

/-- 設定14.1の翻訳後の事実を選んだ宣言までたどるための API。 -/
def TranslatedAtom.declaration {P : PrimitivePresentation.{u}} {i : Interpretation P.theory T} :
    TranslatedAtom i B → Declaration P
  | .state s _ => .sort s
  | .graph op _ _ _ => .ofOperation op
  | .relation r _ _ => .relation r
  | .partialDomain p _ _ => .partialOp p

variable {a b : Reading.{u,v,w,x}}

/-- 設定14.1の reading 射を選択した評価事実に適用する。 -/
def readAtom (c : ReadingComparison a b) (s : Selection a) (f : s.facts) :
    TranslatedAtom c.interpretation b.structureData :=
  mapEvaluationAtom c.interpretation c.state f.val

/-- 設定14.1の選択との整合。翻訳先で評価しても観測の由来は元の宣言である。 -/
theorem readAtom_declaration (c : ReadingComparison a b) (s : Selection a) (f : s.facts) :
    (readAtom c s f).declaration (P := a.presentation) = Declaration.ofFact f.val := by
  rcases f with ⟨f, hf⟩
  cases f <;> rfl

variable {sig : Signature.{u}}

/-- 設定14.1の項内の原始操作の出現。引数には第1部の型付き位置を使う。 -/
inductive PrimitiveOccurrence (op : Operation sig) :
    {Γ : List sig.SortType} → {t : sig.SortType} → Term sig Γ t → Type u
  /-- 項の根にある適用。 -/
  | root {Γ} (args : ∀ {t}, Var op.arity.inputs t → Term sig Γ t) :
      PrimitiveOccurrence op (.app op args)
  /-- 引数の一つに含まれる出現。 -/
  | argument {Γ t} (outer : Operation sig)
      (args : ∀ {s}, Var outer.arity.inputs s → Term sig Γ s) (k : Var outer.arity.inputs t) :
      PrimitiveOccurrence op (args k) → PrimitiveOccurrence op (.app outer args)
  /-- 厳格な束縛で最初に評価する式の中の出現。 -/
  | boundValue {Γ s t} {z : Term sig Γ s} {body : Term sig (s :: Γ) t} :
      PrimitiveOccurrence op z → PrimitiveOccurrence op (.letBind z body)
  /-- 新しい変数を使える本体の中の出現。 -/
  | body {Γ s t} {z : Term sig Γ s} {b : Term sig (s :: Γ) t} :
      PrimitiveOccurrence op b → PrimitiveOccurrence op (.letBind z b)

namespace PrimitiveOccurrence

variable {op : Operation sig} {Γ : List sig.SortType} {s t : sig.SortType}

/-- 設定14.1の出現の区別。同じ原始操作を束縛する式と本体の両方で使うと、
同じ項内の異なる位置を得る。 -/
theorem boundValue_ne_body {z : Term sig Γ s} {b : Term sig (s :: Γ) t}
    (left : PrimitiveOccurrence op z) (right : PrimitiveOccurrence op b) :
    boundValue (body := b) left ≠ body (z := z) right := by
  intro h
  cases h

/-- 設定14.1の出現の API。項の評価があれば、経路をたどった先の原始操作にも
入力と値がある。束縛の本体には、最初の式の値で拡張した組を渡す。 -/
theorem exists_graph {term : Term sig Γ t} (pos : PrimitiveOccurrence op term)
    (M : Structure sig) :
    ∀ (e : Assignment M.carrier Γ) (y : M.carrier t), term.Evaluates M e y →
      ∃ xs v, M.Graph op xs v := by
  induction pos with
  | root args =>
    intro e y hy
    obtain ⟨xs, _, hg⟩ := hy
    exact ⟨xs, y, hg⟩
  | argument outer args k _ ih =>
    intro e y hy
    obtain ⟨xs, ha, _⟩ := hy
    exact ih e (xs k) (ha k)
  | boundValue _ ih =>
    intro e y hy
    obtain ⟨z, hz, _⟩ := hy
    exact ih e z hz
  | body _ ih =>
    intro e y hy
    obtain ⟨z, _, hb⟩ := hy
    exact ih (Assignment.cons z e) y hb

end PrimitiveOccurrence

end SHIGURE.Transport
