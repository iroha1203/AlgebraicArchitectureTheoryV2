import Formal.SHIGURE.Part5.Transport.SelectionTransport
import Formal.SHIGURE.Part5.Transport.TensorDomainRead

/-!
# 定理14.2　指定テンソル定義域を含む比較に沿った選択観測

## Implementation notes

比較する図式の圏を任意にして、一つの係数変更で必要な条件を満たす対象にも
適用できるようにする。比較先と reading の同定には全域の場合と同じ
readingIso を使う。部分操作については同じ署名で、文脈内の操作と
定義域上の組から一件の観測を作る。入力と出力は同じ図式の値グラフから取る。
-/

noncomputable section
universe u v w x j l
open CategoryTheory
namespace SHIGURE.Transport
open TensorDomainStructure

variable {k : Type u} [CommRing k] {C : Type j} [Category.{l} C]
  {S : Signature.{u}} {F G : C ⥤ Diagrams k S} {a b : Reading.{u,v,w,x}}

/-- 交換同型に沿って純テンソル上の関係を保存し、逆射で反映する。 -/
theorem tensorDomain_map_relation_iff (χ : F ≅ G) (M : C) (r : S.Rel)
    (xs : Assignment (fun s => (F.obj M).carrier s) (S.relInputs r)) :
    let e := (tensorDomainRead k S).mapIso (χ.app M)
    tensorTuple (F.obj M) xs ∈ (F.obj M).rel r ↔
      tensorTuple (G.obj M) (xs.map e.hom.onSort) ∈ (G.obj M).rel r := by
  intro e
  exact ⟨e.hom.relation_mem r xs, Structure.reflects_relations e r xs⟩

/-- 値を記録しない場合にも交換同型は指定定義域への所属を保存し反映する。 -/
theorem tensorDomain_map_partial_iff (χ : F ≅ G) (M : C) (p : S.Partial)
    (xs : Assignment (fun s => (F.obj M).carrier s) (S.partialArity p).inputs) :
    let e := (tensorDomainRead k S).mapIso (χ.app M)
    tensorTuple (F.obj M) xs ∈ (F.obj M).dom p ↔
      tensorTuple (G.obj M) (xs.map e.hom.onSort) ∈ (G.obj M).dom p := by
  intro e
  exact ⟨e.hom.partial_mem p xs, Structure.reflects_domains e p xs⟩

/-- 係数変更と引き戻しを交換する同型に沿って、純テンソル上での指定定義域への
所属と部分操作の値が両方向に対応する。 -/
theorem tensorDomain_map_graph_iff (χ : F ≅ G) (M : C) (p : S.Partial)
    (xs : Assignment (fun s => (F.obj M).carrier s) (S.partialArity p).inputs)
    (y : (F.obj M).carrier (S.partialArity p).output) :
    let e := (tensorDomainRead k S).mapIso (χ.app M)
    (tensorTuple (F.obj M) xs, y) ∈
        TensorClause.valueGraph ((F.obj M).dom p) ((F.obj M).partialValue p) ↔
      (tensorTuple (G.obj M) (xs.map e.hom.onSort), e.hom.onSort (S.partialArity p).output y) ∈
        TensorClause.valueGraph ((G.obj M).dom p) ((G.obj M).partialValue p) := by
  intro e
  rw [← tensorDomain_graph_iff, ← tensorDomain_graph_iff]
  refine ⟨e.hom.map_graph (.partialOp p) xs y, fun h => ?_⟩
  have back := e.inv.map_graph (.partialOp p) _ _ h
  have hy : e.inv.onSort (S.partialArity p).output (e.hom.onSort _ y) = y :=
    (Structure.isoComponent e _).symm_apply_apply y
  rw [Structure.assignment_hom_inv e] at back
  rw [← hy]
  exact back

/-- 定理14.2の交換同型の成分で、指定部分操作を含む事実、入力と値域変更、
Law の側と存在証人を同じ reading へ運ぶ。 -/
theorem tensorDomain_selected (χ : F ≅ G) (M : C) (c : ReadingComparison a b) (s : Selection a)
    (p : S = a.presentation.signature)
    (h : HEq ((tensorDomainRead k S).obj (G.obj M)) a.structureData) :
    let e := readingIso a ((tensorDomainRead k S).mapIso (χ.app M)) p h
    (∀ z : s.facts, mapEvaluationAtom c.interpretation (c.state.comp e.hom)
        (StructureMap.mapAtom e.inv z.val) = readAtom c s z) ∧
    (∀ (O : Type u) (v : b.observation.Output → O) (t : s.inputs),
      let y := fun j => e.inv.onSort (a.observation.product.sort j) (t.val j)
      v (b.observation.read (c.contexts.mapValues (c.state.comp e.hom).onSort y)) =
        v (c.value (a.observation.read t.val))) ∧
    (∀ l : s.laws,
      let φ := LawSide.formula (a.presentation.laws.statement l.val.name) l.val.side
      let y := l.val.args.map e.inv.onSort
      φ.Holds _ y → (c.interpretation.translation.formula φ).Holds b.structureData
        (c.interpretation.mapStates (c.state.comp e.hom) y)) ∧
    (∀ {Γ : List a.presentation.signature.SortType} {t : a.presentation.signature.SortType}
      {φ : Formula a.presentation.signature (t :: Γ)} {z : Assignment a.structureData.carrier Γ}
      (d : Witness a.structureData φ z),
      let y := (c.state.comp e.hom).onSort t (previousWitness e d).value
      y = (sendWitness c d).value ∧
        (c.interpretation.translation.formula φ).Holds b.structureData
          (Assignment.cons y (c.interpretation.mapStates c.state z))) := by
  intro e
  exact ⟨selected_fact e c s, fun _ v => selected_input e c s v,
    selected_law e c s, fun d => selected_witness e c d⟩

/-- 設定14.1の実際の部分グラフの選択。文脈にある宣言と純テンソルの所属から
値を読み、選択した事実の翻訳がその入力と出力のグラフであることと、
同じ入力で翻訳先の指定定義域の式が成立することを示す。 -/
theorem tensorDomain_select_partial {F G : C ⥤ Diagrams k a.presentation.signature}
    (χ : F ≅ G) (M : C) (c : ReadingComparison a b)
    (h : (tensorDomainRead k a.presentation.signature).obj (G.obj M) = a.structureData)
    (p : a.presentation.signature.Partial)
    (hp : Declaration.partialOp p ∈ a.context.declarations)
    (xs : Assignment (fun s => (F.obj M).carrier s) (a.presentation.signature.partialArity p).inputs)
    (hx : tensorTuple (F.obj M) xs ∈ (F.obj M).dom p) :
    let e := (tensorDomainRead k a.presentation.signature).mapIso (χ.app M) ≪≫ eqToIso h
    let y := (F.obj M).partialValue p ⟨tensorTuple (F.obj M) xs, hx⟩
    let f := StructureMap.mapAtom e.hom (.partialGraph p ⟨xs, hx⟩ y rfl)
    let m := c.state.comp e.hom
    let zs := c.interpretation.mapStates m xs
    let z := m.onSort (a.presentation.signature.partialArity p).output y
    ∃ (s : Selection a) (t : s.facts)
      (hg : (c.interpretation.translation.operation (.partialOp p)).graph.Holds b.structureData
        (Assignment.cons z zs)),
      t.val = f ∧ readAtom c s t = .graph (.partialOp p) zs z hg ∧
        (c.interpretation.translation.partialDomain p).Holds b.structureData zs := by
  intro e y f m zs z
  let s : Selection a :=
    { facts := {f}
      declared := by
        intro g hg
        obtain rfl := Set.mem_singleton_iff.mp hg
        exact hp
      inputs := ∅
      laws := ∅
      named := fun _ hg => False.elim hg }
  have hg := translated_graph c.interpretation m (.partialOp p) xs y
    (((tensorDomainRead k a.presentation.signature).obj (F.obj M)).graph_partial_iff p xs y |>.mpr
      ⟨hx, rfl⟩)
  exact ⟨s, ⟨f, Set.mem_singleton _⟩, hg, rfl, rfl,
    translated_domain_of_graph c.interpretation c.targetModel p zs z hg⟩

end SHIGURE.Transport
