import Formal.SHIGURE.Part4.Ariadne.FreezeExactData

/-! # Dual exactness over a field in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {R : Type*} [CommRing R] {A B C : Type*} (W : Type*)
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup W]
  [Module R A] [Module R B] [Module R C] [Module R W]

/-- Over a field, extending functionals supplies the last surjection.
The finite-dimensional case needs no extra choices of coordinates. -/
theorem field_exact {k : Type*} [Field k] [Module k A] [Module k B] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (hf : Function.Injective f)
    (h : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective g.dualMap ∧ Function.Exact g.dualMap f.dualMap ∧
      Function.Surjective f.dualMap :=
  ⟨pull_injective k g hg, pull_exact k f g h hg, LinearMap.dualMap_surjective_of_injective hf⟩

end SHIGURE.Ariadne.Freeze
