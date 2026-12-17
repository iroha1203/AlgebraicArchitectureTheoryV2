import Formal.SHIGURE.Part4.Ariadne.FreezeQuotMap

/-! # The quotient of annihilators in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {R : Type*} [CommRing R] {V H : Type*} (W : Type*)
  [AddCommGroup V] [AddCommGroup H] [AddCommGroup W]
  [Module R V] [Module R H] [Module R W] {G Z : Submodule R V}

/-- Dual cycles modulo those killing all closed corrections. -/
abbrev ratio (G Z : Submodule R V) :=
  annihilator W G ⧸ (annihilator W Z).comap (annihilator W G).subtype

variable (p : Projection G Z H) (h : Function.Surjective (pull W Z.subtype))

/-- The dual of the prescribed H is obtained as Gᗮ modulo Zᗮ. -/
def Projection.dual : ratio W G Z ≃ₗ[R] (H →ₗ[R] W) :=
  (Submodule.quotEquivOfEq _ _ (p.descend_ker W).symm).trans
    ((p.descend W).quotKerEquivOfSurjective (p.surjective W h))

/-- The representative pair evaluates by ordinary application on V. -/
theorem Projection.dual_apply (φ : annihilator W G) (z : Z) :
    p.dual W h (Submodule.Quotient.mk φ) (p.q z) = φ.val z.val :=
  p.descend_apply W φ z

end SHIGURE.Ariadne.Freeze
