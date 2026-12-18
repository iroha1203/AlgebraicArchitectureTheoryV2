import Formal.SHIGURE.Part5.Transport.SelectionTransport
import Formal.SHIGURE.Part5.Transport.CopyingComparison

/-!
# 定理14.2　複製方式の切断の比較に沿う指定観測

## Implementation notes

比較の成分を相対テストの切断に制限する。存在式にはそのテストで実際に
与えられた証人を使い、局所的な存在から大域切断の存在を仮定しない。
-/

noncomputable section
universe u v w x
open CategoryTheory AlgebraicGeometry
namespace SHIGURE.Transport
open Copying SemanticChanges SemanticChanges.CopyingTheory

variable {S T : Theory.{u}} {X Y : Scheme.{u}} (i : Interpretation S T) (f : Y ⟶ X)
  (U : (Over Y)ᵒᵖ) (M : Models T X)
  {a b : Reading.{u,v,w,x}} (c : ReadingComparison a b) (s : Selection a)
  (p : S.signature = a.presentation.signature)
  (h : HEq ((sectionRead S U).obj
      ((restrictCopyingCoefficients T f ⋙ CopyingTheory.pullback i Y).obj M))
    a.structureData)

/-- 複製方式の切断の比較の両端で、選択した事実、入力組、Law の側と証人を照合する。 -/
theorem copying_selected :
    let e := readingIso a ((sectionRead S U).mapIso ((CopyingTheory.interchange i f).app M)) p h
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
