import Formal.SHIGURE.Part5.Transport.CompletePrimitiveLaws
import Formal.SHIGURE.Part5.Transport.CompleteBits

/-!
# 系14.10a　状態射と観測を含む記録

## Implementation notes

同じ Bool でも状態と観測値の役割を区別する。状態を反転し値を固定すると、
観測は入力側の反転を受ける。出力とパラメータを既存の零項規則の型名に載せ、
条件を満たす記録だけでなく生記録全体にも作用させる。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.StateTest

/-- false は状態、true は観測値を表す二種類の原始成分。 -/
def coord : Bool → (Bool ≃ Bool)
  | false => Bits.flip
  | true => Equiv.refl Bool

/-- 状態の型の式。 -/
def state : RecordType (X := fun _ => Bool) (Y := fun _ => Bool) coord Bool := .atom false

/-- 観測値の型の式。 -/
def value : RecordType (X := fun _ => Bool) (Y := fun _ => Bool) coord Bool := .atom true

/-- 状態射、観測、初期状態を持つ離散記録。 -/
abbrev Raw := Discrete ((Bool → Bool) × (Bool → Bool) × Bool)

/-- 二つの写像の入力と初期状態はどれも同じ状態の型を使う。 -/
def record : RecordType (X := fun _ => Bool) (Y := fun _ => Bool) coord Raw :=
  ((state.arrow state).pair ((state.arrow value).pair state)).discrete

/-- 真の状態を指定して定数状態射と恒等観測を作る零項規則。 -/
def data : RuleData BitRules.shape where
  Data _ := Raw
  Parameter _ := Bool
  domain _ := {x | x.1 = true}
  interpret _ x := .mk (fun _ => x.val.1, id, x.val.1)

/-- 系14.10a の記録と規則の輸送に使う座標。適用域も同じ状態成分で移す。 -/
def change : Coordinates data :=
  RecordType.coordinates (R := data) (fun _ => record) (fun _ => state)
    (fun _ => .member state.change Prod.fst {true}) (fun _ => rfl)

/-- 規則を一回適用するための元の入力。 -/
def input : data.domain () := ⟨(true,fun j => Fin.elim0 j),rfl⟩

/-- 定数射は値が反転し、観測は入力側が反転する。 -/
theorem interpret :
    change.target.interpret () (change.allowed () input) =
      (Discrete.mk ((fun _ => false),Bool.not,false) : Raw) :=
  (change.forward.interpret_comm () input).symm

/-- 観測値は保たれるが、観測を取り替えなければ値は異なる。 -/
theorem observation :
    let x : Raw := data.interpret () input
    let y : Raw := change.forward.onData () x
    y.as.2.1 (y.as.1 y.as.2.2) = x.as.2.1 (x.as.1 x.as.2.2) ∧
      x.as.2.1 (y.as.1 y.as.2.2) ≠ x.as.2.1 (x.as.1 x.as.2.2) :=
  ⟨rfl,Bool.false_ne_true⟩

/-- 初期状態が真であることを要求する式。 -/
def start : Test Raw := .member state.change (fun x => x.as.2.2) {true}

/-- 状態の指定をともに運んだ場合だけ、移した出力を許容する。 -/
theorem accepts :
    let y : Raw := change.forward.onData () (data.interpret () input)
    y ∈ (start.move record.change).holds ∧ y ∉ start.holds :=
  ⟨(start.move_iff record.change (data.interpret () input)).mpr rfl,Bool.false_ne_true⟩

/-- 記録全体の比較は離散。 -/
instance rawGroupoid : Groupoid (data.Data BitRules.shape.outputType) :=
  inferInstanceAs (Groupoid Raw)

/-- 初期状態を制約し、二つの記録を証人に取る。 -/
def rules : Rules data (.pair (.atom ()) (.atom ())) where
  Q _ := start.holds
  invariant {x y} f := by
    have h : x = y := Discrete.ext (Discrete.eq_of_hom
      (X := (show Raw from x)) (Y := (show Raw from y)) f)
    rw [h]
  syntaxData := ⟨RuleComparisonGraph.recordArrows _,fun _ _ f h => f = h⟩
  witness x := (x,x)

/-- 実際の記録を運ぶ関手は初期状態の指定に制限しても同値。 -/
theorem equivalent :
    (change.reading rules (fun _ => start) (fun _ => rfl)).admitted.IsEquivalence :=
  change.admitted_equivalence _ _ _

end SHIGURE.Transport.Solution.Complete.StateTest
