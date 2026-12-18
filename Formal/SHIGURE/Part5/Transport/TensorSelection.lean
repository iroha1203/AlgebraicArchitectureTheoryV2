import Formal.SHIGURE.Part5.Transport.SelectionTransport
import Formal.SHIGURE.Part5.Transport.TensorObservation

/-!
# 定理14.2　テンソル交換に沿う指定観測

## Implementation notes

第7章のテンソル表示の署名を第1章の reading の署名と同定する。
Law はテンソル式で与えられるため、両表示で識別子の型を同じとは仮定しない。
-/

noncomputable section
universe u v w x
open CategoryTheory
namespace SHIGURE.Transport
open SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] {P Q : SemanticChanges.TensorTheory.Presentation k}
  (i : SemanticChanges.TensorTheory.Interpretation P Q)
  {A B : CommAlgCat.{u} k} (f : A ⟶ B) (M : SemanticChanges.TensorTheory.Models Q A)
  {a b : Reading.{u,v,w,x}} (c : ReadingComparison a b) (s : Selection a)
  (p : P.signature = a.presentation.signature)
  (h : HEq ((tensorRead P B).obj ((coefficientChange Q f ⋙ modelPullback i B).obj M))
    a.structureData)

/-- テンソル交換の両端で、選択した事実、入力組、Law の側と証人を照合する。 -/
theorem tensor_selected :
    let e := readingIso a ((tensorRead P B).mapIso ((eqToIso (model_coefficient_square i f)).app M)) p h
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
