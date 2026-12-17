import Formal.SHIGURE.Part4.Ariadne.FreezeAnnSum

/-! # The annihilator laws for a vector space in Theorem 11.23

## Implementation notes

The common annihilator takes values in a separate module because the
integer case uses a subgroup of ℚ/ℤ. For scalar values this is mathlib's
dual annihilator. We use its two lattice laws directly for the field case.
-/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

variable {k : Type*} [Field k] [Module k A] [Module k B]

/-- With scalar values the general construction recovers the usual annihilator. -/
theorem annihilator_eq_dualAnnihilator (U : Submodule k A) :
    annihilator k U = U.dualAnnihilator := rfl

/-- Extend functionals from every submodule of a vector space. -/
theorem linear_onto (U : Submodule k A) :
    Function.Surjective (pull k U.subtype) :=
  LinearMap.dualMap_surjective_of_injective U.injective_subtype

/-- Both annihilator identities on a vector space. -/
theorem linear_laws (U V : Submodule k A) :
    annihilator k (U ⊔ V) = annihilator k U ⊓ annihilator k V ∧
    annihilator k (U ⊓ V) = annihilator k U ⊔ annihilator k V :=
  ⟨U.dualAnnihilator_sup_eq V, Subspace.dualAnnihilator_inf_eq U V⟩

/-- Dual kernels and images of a differential with values in a vector space. -/
theorem linear_images (d : A →ₗ[k] B) :
    annihilator k d.range = (pull k d).ker ∧
    annihilator k d.ker = (pull k d).range :=
  ⟨ann_image k d, ann_kernel k d (linear_onto _)⟩

end SHIGURE.Ariadne.Freeze
