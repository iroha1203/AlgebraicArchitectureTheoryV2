import Formal.SHIGURE.Part4.Ariadne.FreezeAnnSum
import Formal.SHIGURE.Part4.Ariadne.FreezeExactFinite

/-! # The annihilator laws for a group killed by m in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

variable {m : ℕ} (a : ∀ x : A, m • x = 0) (b : ∀ y : B, m • y = 0)

include a in
/-- Extend functionals from every submodule of a group killed by m. -/
theorem integer_onto (U : Submodule ℤ A) :
    Function.Surjective (pull (fractions m) U.subtype) :=
  integer_extend a _ U.injective_subtype

include a in
/-- Both annihilator identities on a group killed by m. -/
theorem integer_laws (U V : Submodule ℤ A) :
    annihilator (fractions m) (U ⊔ V) = annihilator (fractions m) U ⊓ annihilator (fractions m) V ∧
    annihilator (fractions m) (U ⊓ V) = annihilator (fractions m) U ⊔ annihilator (fractions m) V :=
  ⟨ann_sup (fractions m) U V, ann_inf (fractions m) U V (integer_onto a)⟩

include b in
/-- Dual kernels and images of a differential with values in a group killed by m. -/
theorem integer_images (d : A →ₗ[ℤ] B) :
    annihilator (fractions m) d.range = (pull (fractions m) d).ker ∧
    annihilator (fractions m) d.ker = (pull (fractions m) d).range :=
  ⟨ann_image (fractions m) d, ann_kernel (fractions m) d (integer_onto b _)⟩

end SHIGURE.Ariadne.Freeze
