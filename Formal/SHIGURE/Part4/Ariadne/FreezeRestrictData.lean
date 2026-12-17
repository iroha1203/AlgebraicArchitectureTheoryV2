import Formal.SHIGURE.Part4.Ariadne.FreezeQuotEquiv
import Formal.SHIGURE.Part4.Ariadne.FreezeAnnSum

/-! # The frozen support quotient of Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {R : Type*} [CommRing R] {V H : Type*} (W : Type*)
  [AddCommGroup V] [AddCommGroup H] [AddCommGroup W]
  [Module R V] [Module R H] [Module R W] {G Z : Submodule R V}
variable {U : Submodule R V} {T : Type*} [AddCommGroup T] [Module R T]
  (p : Projection G Z H) (s : Projection (G ⊓ U) (Z ⊓ U) T)
  (j : T →ₗ[R] H) (e : ∀ x : ↥(Z ⊓ U), j (s.q x) = p.q ⟨x.val,x.property.1⟩)

/-- The submodule of functionals supported on the frozen coordinates. -/
abbrev supported (G U : Submodule R V) :=
  annihilator W G ⊓ annihilator W U

/-- The numerator maps to the unrestricted dual by descent through Z. -/
def Projection.frozenMap (U : Submodule R V) :
    supported W G U →ₗ[R] (H →ₗ[R] W) :=
  (p.descend W).comp (Submodule.inclusion inf_le_left)

/-- Evaluate a supported representative on the class of a cocycle. -/
theorem Projection.frozen_apply (φ : supported W G U) (z : Z) :
    p.frozenMap W U φ (p.q z) = φ.val z.val :=
  p.descend_apply W ⟨φ.val,φ.property.1⟩ z

/-- The kernel consists of dual coboundaries with the same support. -/
theorem Projection.frozen_ker (U : Submodule R V) :
    (p.frozenMap W U).ker = (supported W Z U).comap (supported W G U).subtype := by
  ext φ
  change (⟨φ.val,φ.property.1⟩ : annihilator W G) ∈ (p.descend W).ker ↔
    φ.val ∈ supported W Z U
  rw [p.descend_ker W]
  exact ⟨fun h => ⟨h,φ.property.2⟩,fun h => h.1⟩

end SHIGURE.Ariadne.Freeze
