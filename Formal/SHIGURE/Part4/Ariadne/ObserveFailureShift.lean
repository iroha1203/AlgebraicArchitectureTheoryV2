import Formal.SHIGURE.Part4.Ariadne.ObserveInputQuotient
import Formal.SHIGURE.Part4.Ariadne.ObserveInputTest

/-! # Allowing a globally effective correction that is locally forbidden -/

noncomputable section
namespace SHIGURE.Ariadne.Observation
open ParallelEdges AffineTower
namespace Missing
local notation "v" => inputs 1 1
local notation "D" => selection (ops v) (ops v)
local notation "U" => region false

/-- In the full problem both face equations say y = 1. -/
theorem full_iff (x : design.C1 D ∅) :
    design.d1 D ∅ x = -design.P.defect (diagram v) (law v) ↔
      common v ⟨x.val,x.property.1⟩ = 1 := by
  let a : fixed.rel1 D := ⟨x.val,x.property.1⟩
  have test (i : cells.F) :
      (design.d1 D ∅ x).val i = (-design.P.defect (diagram v) (law v)).val i ↔
        common v a = 1 := by
    change (fixed.rd1 D a).val i = -((diagram v).delta i) ↔ _
    rw [← (label (ops v) (ops v) Vertex.t).injective.eq_iff,face_read,map_neg,defect_read,neg_neg]
    cases i <;> rfl
  exact ⟨fun h => (test false).mp (congrFun (congrArg Subtype.val h) false),
    fun h => Subtype.ext (funext fun i => (test i).mpr h)⟩

/-- The local equation has left side zero and required value one. -/
theorem zero_one (x : permitted design D U ∅) :
    localD design D U ∅ x = -LocalKernel.defect design.P U (diagram v) (law v) ↔
      (0 : F) * readLocal v false x.val = 1 := by
  have h : readLocal v false x.val = 0 := by
    unfold readLocal
    rw [x.property _ (by simp),map_zero]
  rw [Subtype.ext_iff]
  change (U).d1 D x.val.val = -(U).delta (diagram v) ↔ _
  rw [local_iff,h,zero_mul]
  rfl

/-- Local nonvanishing does not imply global nonvanishing when the
permission hypothesis fails. -/
theorem failure :
    localClass design U ∅ (diagram v) (law v) ≠ 0 ∧
      fullClass design ∅ (diagram v) (law v) = 0 := by
  constructor
  · intro hz
    obtain ⟨x,hx⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
    have h := (zero_one (-x)).mp (by rw [map_neg,hx])
    exact zero_ne_one ((zero_mul _).symm.trans h)
  · apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨-shiftOne,?_⟩
    rw [map_neg,(full_iff shiftOne).mpr (common_place v 1),neg_neg]

end Missing
end SHIGURE.Ariadne.Observation
