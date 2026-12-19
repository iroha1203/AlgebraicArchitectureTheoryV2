import Formal.SHIGURE.Part5.Diagnostics.CoverCellsExample
import Formal.SHIGURE.Part5.Diagnostics.LawSum

/-!
# 定義16.1　宣言被覆から得る実際の診断複体

## Implementation notes

第3章の二被覆で、同じループの三出現を残した面を計算する。係数は任意の診断係数環を使う。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Diagnostic.CoverExample

variable (Λ : Type*) [CommRing Λ]

/-- 定義16.1 の全データを第3章の二被覆から構成する。 -/
def input : Input data diagram.cells Unit where
  q := q
  surj := surjective
  sufficient := sufficient
  support := support
  mono := support_mono

/-- 定義16.1 の可視な面。二つの出現を区別する。 -/
def visibleFace (i : Bool) : (input.visible label).F :=
  ⟨(false, i), (), (face_mem_iff _).mpr rfl, label_eq⟩

/-- 定義16.1 の可視なループ。 -/
def visibleEdge (i : Bool) : (input.visible label).E :=
  ⟨(false, i), (), (edge_mem_iff _).mpr rfl, label_eq⟩

/-- 定義16.1 の実例。区別された出現は可視性を取っても同じ座標にはならない。 -/
theorem edge_ne : visibleEdge false ≠ visibleEdge true :=
  fun h => Bool.false_ne_true (congrArg (fun e => (show Bool × Bool from e.val).2) h)

/-- 定義16.1 の実例。交代和で後ろの二項が消え、最初の辺の係数が残る。 -/
theorem repeat_value (x : Family.C1 input.visible Λ) (i : Bool) :
    (input.complex Λ).d 1 2 x label (visibleFace i) = x label (visibleEdge i) := by
  rw [Input.d_one]
  change x label (visibleEdge i) - x label (visibleEdge i) + x label (visibleEdge i) = _
  rw [sub_self, zero_add]

/-- 定義16.1 の実例から得た閉元は、直前の微分の像ならば零類を表す。 -/
theorem class_zero (n : ℤ) (z : LinearMap.ker ((input.complex Λ).d n (n+1)).hom) :
    classOf (input.complex Λ) n z = 0 ↔
      z.val ∈ LinearMap.range ((input.complex Λ).d (n-1) n).hom :=
  classOf_eq_zero_iff _ _ _

end SHIGURE.Diagnostic.CoverExample
