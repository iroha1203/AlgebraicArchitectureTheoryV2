import Formal.SHIGURE.Part3.SemanticChanges.CopyingTheorySemantics
import Formal.SHIGURE.Part5.Transport.AtomGraph

/-!
# 定理14.2　複製された宣言の点ごとの評価

## Implementation notes

分裂表示での一般化された元は局所定数な切断である。第4章の定数層での
正の式の解釈を、翻訳した組の各点での評価に適用する。存在量化のもとで
大域的な証人を要求せず、空スキームにも同じ比較を使う。
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
universe u
namespace SHIGURE.Transport
open Copying SemanticChanges.CopyingTheory

variable {S T : Theory.{u}} (i : Interpretation S T) (R : Type u) [CommRing R]
  (M : Model T) (U : (Over (Spec (CommRingCat.of R)))ᵒᵖ)

local notation "orig" => Functor.obj (constantCopyingModelFunctor T R) M
local notation "red" => Functor.obj (constantCopyingModelFunctor S R) (Interpretation.pullbackModel i M)

/-- 分裂表示の入力の並べ替えは、すべての点で第2章の sort の置換になる。 -/
theorem point_reindex {Γ : List S.signature.SortType}
    (a : (sheafTuple (red).obj.carrier Γ).val.obj U) (z : U.unop.left) :
    nativeAssignmentAt M.obj ((renameTuple i.onSort (orig).obj.carrier Γ).val.app U a) z =
      (nativeAssignmentAt (i.pullback.obj M).obj a z).mapSorts (X := M.obj.carrier) i.onSort := by
  apply Assignment.ext_mapSorts i.onSort
  intro s v
  rw [Assignment.mapSorts_apply]
  exact congrArg (fun b : LocallyConstant U.unop.left (M.obj.carrier (i.onSort s)) => b z)
    (Assignment.mapSorts_apply (X := fun t => LocallyConstant U.unop.left (M.obj.carrier t))
      i.onSort a v)

/-- 翻訳された正の式と、先に引き戻したモデル上の正の式の部分層を比較する。 -/
theorem copy_formula {Γ : List S.signature.SortType} (p : Formula S.signature Γ)
    (a : (sheafTuple (red).obj.carrier Γ).val.obj U) :
    a ∈ (predicate i orig (i.translation.formula p)).carrier.obj U ↔
      a ∈ ((red).obj.interpretFormula p).carrier.obj U := by
  change (renameTuple i.onSort (orig).obj.carrier Γ).val.app U a ∈
      ((constantStructure _ M.obj).interpretFormula (i.translation.formula p)).carrier.obj U ↔
    a ∈ ((constantStructure _ (i.pullback.obj M).obj).interpretFormula p).carrier.obj U
  rw [mem_constantFormula_iff, mem_constantFormula_iff]
  apply forall_congr'
  intro z
  rw [point_reindex i R M U a z]
  exact (i.pullback_formula_iff M.obj M.property p _).symm

/-- 原始操作の値を切断上で観測すると、翻訳項のグラフに入る。 -/
theorem copy_graph (o : Operation S.signature)
    (a : (sheafTuple (red).obj.carrier o.arity.inputs).val.obj U)
    (y : ((red).obj.carrier o.arity.output).val.obj U)
    (h : ((red).obj.sections U).Graph o a y) : Graph i orig o U a y := by
  apply (mem_constantFormula_iff M.obj (i.translation.operation o).graph _).mpr
  intro z
  have hg := (evaluateConstantSections (i.pullback.obj M).obj U.unop z).map_graph o a y h
  have ht := (i.pullback_graph_iff M.obj M.property o _ _).mp hg
  let b : LocallyConstant U.unop.left (M.obj.carrier (i.onSort o.arity.output)) := y
  have he : nativeAssignmentAt M.obj
      (Assignment.cons (X := fun s => ((orig).obj.carrier s).val.obj U)
        (s := i.onSort o.arity.output) y
        ((renameTuple i.onSort (orig).obj.carrier o.arity.inputs).val.app U a)) z =
      Assignment.cons (b z)
        (nativeAssignmentAt M.obj
          ((renameTuple i.onSort (orig).obj.carrier o.arity.inputs).val.app U a) z) := by
    apply Assignment.ext
    intro s v
    cases v <;> rfl
  rw [he, point_reindex i R M U a z, Term.holds_graph_iff, Term.mem_eval_iff]
  exact ht

end SHIGURE.Transport
