import Formal.SHIGURE.Part5.Transport.Observation

/-!
# 定理14.2　可逆な状態対応での反映

## Implementation notes

理論の翻訳が可逆である必要はない。比較先を第2章の関手で引き戻した
後の構造同型を使う。状態集合上の全単射だけから関係を反映させないため、
逆向きにも構造保存を用いる。
-/

universe u v w x
namespace SHIGURE.Transport
open CategoryTheory

variable {S T : Theory.{u}} (i : Interpretation S T) {B : Structure T.signature}
  {m : T.Holds B} {A : Structure S.signature}
  (e : A ≅ i.pullbackStructure B m)

/-- 逆の構造保存射を入力の組に作用させて正の式を反映する。 -/
theorem formula_iff {Γ : List S.signature.SortType}
    (p : Formula S.signature Γ) (x : Assignment A.carrier Γ) :
    p.Holds A x ↔ (i.translation.formula p).Holds B (i.mapStates e.hom x) := by
  refine Iff.trans ?_ (i.pullback_formula_iff _ m p _)
  let h : StructureMap A (i.pullbackStructure B m) := e.hom
  let k : StructureMap (i.pullbackStructure B m) A := e.inv
  refine ⟨h.holds_map p x, fun t => ?_⟩
  have back := k.holds_map p (x.map h.onSort) t
  exact (Structure.assignment_hom_inv e x) ▸ back

/-- 同じ入力と値において翻訳項全体のグラフを反映する。 -/
theorem graph_iff (op : Operation S.signature) (x : Assignment A.carrier op.arity.inputs)
    (y : A.carrier op.arity.output) :
    A.Graph op x y ↔ (i.translation.operation op).Evaluates B
      (i.mapStates e.hom x) (Structure.isoComponent e _ y) := by
  let h : StructureMap A (i.pullbackStructure B m) := e.hom
  let k : StructureMap (i.pullbackStructure B m) A := e.inv
  refine Iff.trans ?_ (i.pullback_graph_iff _ m op (x.map h.onSort) (h.onSort _ y))
  refine ⟨h.map_graph op x y, fun t => ?_⟩
  have back := k.map_graph op (x.map h.onSort) (h.onSort _ y) t
  have hx : (x.map h.onSort).map k.onSort = x := Structure.assignment_hom_inv e x
  have hy : k.onSort _ (h.onSort _ y) = y := (Structure.isoComponent e _).symm_apply_apply y
  rwa [hx, hy] at back

/-- 関係の翻訳先が合成された正の式でも、その成立から元の関係が得られる。 -/
theorem relation_iff (r : S.signature.Rel) (x : Assignment A.carrier (S.signature.relInputs r)) :
    x ∈ A.relation r ↔ (i.translation.relation r).Holds B (i.mapStates e.hom x) := by
  let h : StructureMap A (i.pullbackStructure B m) := e.hom
  exact Iff.trans ⟨h.relation_mem r x, Structure.reflects_relations e r x⟩
    (i.pullback_relation_iff _ m r (x.map h.onSort))

/-- 部分操作の値だけでなく、指定定義域への所属も反映する。 -/
theorem domain_iff (p : S.signature.Partial)
    (x : Assignment A.carrier (S.signature.partialArity p).inputs) :
    x ∈ A.partialDomain p ↔ (i.translation.partialDomain p).Holds B (i.mapStates e.hom x) := by
  let h : StructureMap A (i.pullbackStructure B m) := e.hom
  exact Iff.trans ⟨h.partial_mem p x, Structure.reflects_domains e p x⟩
    (i.pullback_partialDomain_iff _ m p (x.map h.onSort))

/-- 可逆な reading では指定した Law の側の真偽を元の入力で復元できる。 -/
theorem read_law_iff {a b : Reading.{u,v,w,x}} (c : ReadingComparison a b)
    [IsIso (show a.structureData ⟶ _ from c.state)] (s : Selection a) (l : s.laws) :
    let p := LawSide.formula (a.presentation.laws.statement l.val.name) l.val.side
    p.Holds a.structureData l.val.args ↔
      (c.interpretation.translation.formula p).Holds b.structureData
        (c.interpretation.mapStates c.state l.val.args) :=
  formula_iff c.interpretation (asIso (show a.structureData ⟶ _ from c.state)) _ _

end SHIGURE.Transport
