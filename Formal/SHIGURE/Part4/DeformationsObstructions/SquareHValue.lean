import Formal.SHIGURE.Part4.DeformationsObstructions.SquarePrimitive
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffComplex

/-! # Descending the signed sum along the actual Čech projection -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

variable (m : ℕ) [NeZero m]

/-- Two closed cochains yield the same class exactly when the signed sums agree. -/
theorem class_iff (x y : (delta (coeff m) 1).ker) :
    classOf (coeff m) 1 x = classOf (coeff m) 1 y ↔
      total m (edges m x.val) = total m (edges m y.val) := by
  rw [← sub_eq_zero,← map_sub,classOf_zero (n := 0),exact_tuple]
  change total m (edges m (x.val - y.val)) = 0 ↔ _
  rw [map_sub,map_sub,sub_eq_zero]

/-- Read a class using an arbitrary representative. -/
def value (x : H (coeff m) 1) : ZMod m :=
  total m (edges m ((classOf_surjective (coeff m) 1 x).choose).val)

/-- The answer is independent of that choice. -/
theorem value_class (x : (delta (coeff m) 1).ker) :
    value m (classOf (coeff m) 1 x) = total m (edges m x.val) :=
  (class_iff m _ x).mp (classOf_surjective (coeff m) 1 _).choose_spec

/-- Reading the signed sum respects addition in cohomology. -/
theorem value_add (x y : H (coeff m) 1) :
    value m (x+y) = value m x + value m y := by
  obtain ⟨x,rfl⟩ := classOf_surjective (coeff m) 1 x
  obtain ⟨y,rfl⟩ := classOf_surjective (coeff m) 1 y
  rw [← map_add,value_class,value_class,value_class]
  change total m (edges m (x.val + y.val)) = _
  rw [map_add,map_add]

end SHIGURE.Rotation.Square
