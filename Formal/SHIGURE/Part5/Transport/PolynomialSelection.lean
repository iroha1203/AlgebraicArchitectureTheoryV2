import Formal.SHIGURE.Part5.Transport.SelectionTransport
import Formal.SHIGURE.Part5.Transport.PolynomialComparison

/-!
# 定理14.2　多項式方式のテスト上の比較に沿う指定観測

## Implementation notes

各テストで評価した多項式モデルの構造を用いる。交換同型の成分に関手を
適用することで、操作値の保持と指定された観測の比較を同じ射で行う。
-/

noncomputable section
universe u v w x
open CategoryTheory AlgebraicGeometry
namespace SHIGURE.Transport
open PolynomialRealizations (LocallyFreePolynomialModels)
open PolynomialRealizations.LocallyFreePolynomialModels

variable {X Y W : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (i : Interpretation S T) (f : Y ⟶ X) (q : W ⟶ Y) (M : LocallyFreePolynomialModels X T)
  {a b : Reading.{u,v,w,x}} (c : ReadingComparison a b) (s : Selection a)
  (p : S.signature = a.presentation.signature)
  (h : HEq (((M.pullback f).interpretationPullback i).str.toStructure W q)
    a.structureData)

/-- 多項式方式のテスト上の比較の両端で、選択した事実、入力組、Law の側と証人を照合する。 -/
theorem polynomial_selected :
    let e := readingIso a ((evaluate W q ⋙ S.modelProperty.ι).mapIso
      ((eqToIso (interpretation_coefficient_square f i)).app M)) p h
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

end SHIGURE.Transport
