import Formal.SHIGURE.Part4.Ariadne.FreezeCardGenerator

/-! # Reading the complete character of a cyclic group at one -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Every character has an admissible value at one. -/
def atOne (n : ℕ) : (ZMod n →+ AddCircle (1 : ℚ)) →+ fractions n :=
  (AddMonoidHom.eval (1 : ZMod n)).codRestrict _ fun χ => by
    change n • χ 1 = 0
    rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]

/-- Evaluation at the generator is bijective, also for the trivial group. -/
def evaluate (n : ℕ) : (ZMod n →+ AddCircle (1 : ℚ)) ≃+ fractions n where
  toFun := atOne n
  map_add' := map_add (atOne n)
  invFun := cyclicMap n
  left_inv χ := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective x
    rw [cyclicMap_int]
    change j • χ 1 = χ (j : ZMod n)
    rw [← map_zsmul, zsmul_eq_mul, mul_one]
  right_inv x := Subtype.ext (cyclicMap_one n x)

end SHIGURE.Ariadne.Freeze
