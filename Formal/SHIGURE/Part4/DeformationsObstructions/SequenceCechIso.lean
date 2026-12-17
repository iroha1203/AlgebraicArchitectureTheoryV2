import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCechValue

/-! # The Čech group of Example 12.8 and equation (13.5) -/

noncomputable section
namespace SHIGURE.Alternating


open Cech

/-- Exactness gives injectivity and every coordinate occurs on a cocycle. -/
theorem evaluate_bijective : Function.Bijective evaluate := by
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := classOf_surjective coeff 1 x
    obtain ⟨y,rfl⟩ := classOf_surjective coeff 1 y
    rw [evaluate_class,evaluate_class] at h
    exact (class_iff x y).mpr h
  · intro a
    obtain ⟨r,rfl⟩ := (show Function.Surjective project from
      QuotientAddGroup.mk'_surjective changes) a
    obtain ⟨x,rfl⟩ := readEdge.surjective r
    exact ⟨_,evaluate_class ⟨x,closed x⟩⟩

/-- The actual first cohomology group with homogeneous protocol coefficients. -/
def cechIso : H coeff 1 ≃+ Quot :=
  { Equiv.ofBijective _ evaluate_bijective with map_add' := evaluate_add }

/-- Formula for the isomorphism on any cocycle. -/
theorem cech_class (x : (delta coeff 1).ker) :
    cechIso (classOf coeff 1 x) = project (readEdge x.val) := evaluate_class x

end SHIGURE.Alternating
