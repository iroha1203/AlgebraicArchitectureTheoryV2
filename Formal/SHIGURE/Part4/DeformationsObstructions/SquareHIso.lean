import Formal.SHIGURE.Part4.DeformationsObstructions.SquareHValue

/-! # The first cohomology group of the four-cycle -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

variable (m : ℕ) [NeZero m]

/-- The signed sum on classes has trivial fibres and realizes every residue. -/
theorem value_bijective : Function.Bijective (value m) := by
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := classOf_surjective (coeff m) 1 x
    obtain ⟨y,rfl⟩ := classOf_surjective (coeff m) 1 y
    rw [value_class,value_class] at h
    exact (class_iff m x y).mpr h
  · intro a
    obtain ⟨r,rfl⟩ := total_onto m a
    obtain ⟨x,rfl⟩ := (edges m).surjective r
    exact ⟨_,value_class m ⟨x,closed_cochain m x⟩⟩

/-- Cohomology with coefficients in the independently generated quotient. -/
def signed : H (coeff m) 1 ≃+ ZMod m :=
  { Equiv.ofBijective _ (value_bijective m) with map_add' := value_add m }

/-- Computation on a representative gives precisely the signed sum. -/
theorem signed_class (x : (delta (coeff m) 1).ker) :
    signed m (classOf (coeff m) 1 x) = total m (edges m x.val) :=
  value_class m x

end SHIGURE.Rotation.Square
