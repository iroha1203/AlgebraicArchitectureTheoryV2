import Formal.SHIGURE.Part5.Transport.IntertwiningClosure
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialOmittedLawQuotientContext

/-!
# 構成14.10c　理論の商で一致する恒等射の二つの代表

## Implementation notes

第8章の一頂点の例では、全ての元を等しくする Law が二つの定数記号の交換を
恒等射と同一視する。階数 0 では全ベクトルが等しいので、同じ理論の階数を 1 にして
生記録に定数 0 と 1 を置く。恒等射にどの代表を指定するかで単位の保存式を比較する。
-/

open SHIGURE.ConstrainedChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.OmittedLawQuotient

noncomputable section
namespace SHIGURE.Transport.Constraint.Intertwining.Collapse

/-- 定義8.5 の一頂点の入力で、次数上限 0 のまま各定数に一つずつ出力座標を与える。 -/
def rankOne : PolynomialDiagramSpec ℤ :=
  { spec with
    rank := fun _ _ => 1
    sharedRanks := fun _ _ _ => rfl
    fixedRanks := fun b => nomatch b
    extraEquation := fun n => nomatch n
    unitValue := fun n => nomatch n }

/-- 二つの定数を全ての整数代数でそれぞれ 0 と 1 と解釈する。 -/
def constants : NaturalStructure ℤ signature (fun _ => 1) where
  total
    | false => { app := fun _ _ _ _ _ => 0, naturality := fun f _ _ => map_zero f }
    | true => { app := fun _ _ _ _ _ => 1, naturality := fun f _ _ => map_one f }
  quantity q := nomatch q

/-- 一般の入力で定数を評価して得る多項式は、いずれも元の次数上限に収まる。 -/
theorem constants_bounds : constants.HasDegreeBounds (rankOne.degree Vertex.point) := by
  constructor
  · intro b j
    cases b with
    | false => exact Submodule.zero_mem _
    | true =>
      rw [MvPolynomial.mem_restrictTotalDegree]
      exact MvPolynomial.totalDegree_one.le
  · intro q
    exact nomatch q

/-- 次数制限付き係数表示の逆写像で二つの定数を生記録に載せる。 -/
def record : Raw (single rankOne) ℤ where
  index := ⟨PUnit.unit⟩
  data := {
    coefficients := fun v =>
      (boundedPrimitivePolynomialEquiv (rankOne.degree v)).symm ⟨constants, constants_bounds⟩
    matrices := fun e => nomatch e.2.2
    parameters := fun p => nomatch p }
  inverse n := nomatch n

/-- 係数表示の往復で、指定した二つの定数を全ての代数上に回復する。 -/
theorem record_vertex : vertex record Vertex.point = constants :=
  congrArg Subtype.val ((boundedPrimitivePolynomialEquiv (rankOne.degree Vertex.point)).apply_symm_apply
    ⟨constants, constants_bounds⟩)

/-- 元の Law が恒等射と同一視する交換を、単一の翻訳の代表に指定する。 -/
def swapTerms : Terms (single rankOne) where
  term _ _ := representative swapArrow
  represents _ _ := representative_class swapArrow

/-- 同じ階数と理論で恒等翻訳そのものを選べば、生記録上でも単位と積が整合する。 -/
theorem coherent_identity : Coherent (sameTerms rankOne) ℤ := coherent_single rankOne ℤ

/-- 交換を選ぶと、恒等行列が定数 0 を 1 に送る必要があり、生記録の単位が成立しない。 -/
theorem not_coherent_swap : ¬ Coherent swapTerms ℤ := by
  intro c
  obtain ⟨H, hp, he⟩ := c.unit record Vertex.point
  rw [record_vertex] at hp
  have h := (hp ℤ).1 false Assignment.empty
  obtain ⟨xs, _, hg⟩ := h
  have equal := (Structure.graph_total_iff _ _ _ _).mp hg
  change (fun _ : Fin 1 => (1 : ℤ)) = H.app ℤ () (fun _ => 0) at equal
  have fixed := he ℤ () (fun _ => 0)
  rw [act_id] at fixed
  have zero : (fun _ : Fin 1 => (0 : ℤ)) = H.app ℤ () (fun _ => 0) :=
    eq_of_heq (Sigma.mk.inj fixed).2
  exact zero_ne_one (congrFun (zero.trans equal.symm) 0)

end SHIGURE.Transport.Constraint.Intertwining.Collapse
