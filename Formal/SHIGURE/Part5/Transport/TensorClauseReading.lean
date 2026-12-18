import Formal.SHIGURE.Part5.Transport.TensorStage
import Formal.SHIGURE.Part5.Transport.TensorDomainSelection

/-!
# 定理14.2　引き戻しと係数変更を経た部分グラフの記録

## Implementation notes

変更後の実際の図式を読む。比較元の入力に対する所属はその純テンソルで調べる。
記録は交換先の reading の宣言文脈から選び、値はその入力における一意な出力を取る。
-/

open CategoryTheory
universe u v w x j l
noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorDomainStructure

variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  {a b : Reading.{u,v,w,x}} {Q : Signature.{u}}
  {i : SemanticChanges.TensorTheory.Substitution k a.presentation.signature Q}
  (d : Translation i) {C : Type j} [Category.{l} C] (F : C ⥤ Diagrams k Q)
  (u : ∀ X p, Function.Injective (project ((d.graph p).eval (F.obj X))))
  (g : ∀ X, Stage d (F.obj X) R) (X : C)

/-- 実際の交換同型を経て、選んだ入力と出力が翻訳後の同じグラフを与える。 -/
theorem Translation.select_partial (c : ReadingComparison a b)
    (h : (tensorDomainRead R a.presentation.signature).obj
      ((d.change (algebraMap k R)).reduct (g X).model ((g X).unique (u X))) = a.structureData)
    (p : a.presentation.signature.Partial)
    (hp : Declaration.partialOp p ∈ a.context.declarations)
    (xs : Assignment (fun s => (extendTensorAt R (d.reduct (F.obj X) (u X))
      (g X).target).carrier s) (a.presentation.signature.partialArity p).inputs)
    (hx : let D : Diagrams R a.presentation.signature :=
        extendTensorAt R (d.reduct (F.obj X) (u X)) (g X).target
      tensorTuple D xs ∈ D.dom p) :
    let D : Diagrams R a.presentation.signature :=
      extendTensorAt R (d.reduct (F.obj X) (u X)) (g X).target
    let e := (tensorDomainRead R a.presentation.signature).mapIso
      ((g X).comparison (u X)) ≪≫ eqToIso h
    let y := D.partialValue p ⟨tensorTuple D xs, hx⟩
    let m := c.state.comp e.hom
    let zs := c.interpretation.mapStates m xs
    let z := m.onSort (a.presentation.signature.partialArity p).output y
    ∃ (s : Selection a) (t : s.facts)
      (hg : (c.interpretation.translation.operation (.partialOp p)).graph.Holds b.structureData
        (Assignment.cons z zs)),
      t.val = StructureMap.mapAtom e.hom (.partialGraph p ⟨xs,hx⟩ y rfl) ∧
        readAtom c s t = .graph (.partialOp p) zs z hg ∧
        (c.interpretation.translation.partialDomain p).Holds b.structureData zs := by
  have v := tensorDomain_select_partial
    (d.interchange R F (fun Y => (g Y).source) u (fun Y => (g Y).target)
      (fun Y => (g Y).graph) (fun Y => (g Y).relation)) X c h p hp xs hx
  rw [Stage.comparison_app] at v
  exact v

end SHIGURE.Transport.TensorClause
