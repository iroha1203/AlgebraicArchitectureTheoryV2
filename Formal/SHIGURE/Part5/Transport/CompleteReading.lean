import Formal.SHIGURE.Part5.Transport.CompleteRelations

/-!
# 系14.10a　完全対応の原始制約の輸送

## Implementation notes

生記録全体を運ぶ関手は比較の再添字づけから、許容性は各型で
独立に組み直した式から得る。証人は逆対応で読んでから、
その成分を原始型の順方向の写像で運ぶ。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
namespace Coordinates
variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R)
    {W : Witness S} (H : Rules.{u,v,w,z} R W)
    (Q : ∀ i, Test (R.Data i)) (hQ : ∀ i, (Q i).holds = H.Q i)

/-- 許容条件を独立に目標の式で定義する。 -/
def acceptable : AdmissibleData C.target := fun i => ((Q i).move (C.t i)).holds

include hQ in
/-- 独立の条件の保存・反映。 -/
theorem accepts (i : S.TypeName) (x : R.Data i) :
    C.forward.onData i x ∈ C.acceptable Q i ↔ x ∈ H.Q i := by
  rw [← hQ i]
  exact (Q i).move_iff _ x

include hQ in
/-- 目標記録に対する許容条件を元の座標で読む。 -/
theorem restore_accepts (y : C.target.Data S.outputType) :
    y ∈ C.acceptable Q S.outputType ↔ C.restore.obj y ∈ H.Q S.outputType := by
  have h := C.accepts H Q hQ S.outputType (C.restore.obj y)
  have e : C.forward.onData S.outputType (C.restore.obj y) = y :=
    (C.t S.outputType).apply_symm_apply _
  rwa [e] at h

/-- 目標側で定義8.1 の規則と記録を得る。 -/
def rules : Rules C.target W where
  Q := C.acceptable Q
  invariant {x y} f :=
    (C.restore_accepts H Q hQ x).trans
      ((H.invariant (C.restore.map f)).trans (C.restore_accepts H Q hQ y).symm)
  syntaxData := C.syntaxData H.syntaxData
  witness y := W.map C.forward (H.witness (C.restore.obj y))

/-- 設定14.9(1) を満たす原始対応。 -/
def reading : Reading H (C.rules H Q hQ) where
  θ := C.forward
  preserves i {x} := (C.accepts H Q hQ i x).mpr
  witnesses x := congrArg (fun y => W.map C.forward (H.witness y)) (C.back x)
  comparisons := C.arrows
  generators := C.edges H.syntaxData.graph
  relations := C.relations H.syntaxData
  sound := C.sound H.syntaxData.graph

/-- 許容記録への制限でも同値である。 -/
theorem admitted_equivalence : (C.reading H Q hQ).admitted.IsEquivalence := by
  letI : (C.reading H Q hQ).raw.IsEquivalence := C.raw_equivalence
  exact (C.reading H Q hQ).admitted_equivalence
    (fun x => (C.accepts H Q hQ S.outputType x).mp)

end Coordinates
end SHIGURE.Transport.Solution.Complete
