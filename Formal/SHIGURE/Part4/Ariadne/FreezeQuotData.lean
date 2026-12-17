import Formal.SHIGURE.Part4.Ariadne.FreezeAnnData

/-! # A subquotient with its given projection in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {R : Type*} [CommRing R] {V H : Type*} (W : Type*)
  [AddCommGroup V] [AddCommGroup H] [AddCommGroup W]
  [Module R V] [Module R H] [Module R W] {G Z : Submodule R V}

/-- A realization of Z/G in a prescribed module H. The projection and
its kernel are retained to use the original cohomology classes of (11.5). -/
structure Projection (G Z : Submodule R V) (H : Type*) [AddCommGroup H] [Module R H] where
  /-- Every change is closed. -/
  le : G ≤ Z
  /-- The chosen projection from closed cochains. -/
  q : Z →ₗ[R] H
  /-- Every class has a representative. -/
  onto : Function.Surjective q
  /-- The changes are precisely the representatives of zero. -/
  zero (z : Z) : q z = 0 ↔ z.val ∈ G

variable (p : Projection G Z H)

/-- Restrict a dual cycle to Z and descend through the given projection. -/
theorem Projection.factors (φ : annihilator W G) :
    ∃ ψ : H →ₗ[R] W, pull W p.q ψ = pull W Z.subtype φ.val := by
  apply (descends W p.q p.onto _).mpr
  exact fun z hz => (mem_ann W G _).mp φ.property ((p.zero z).mp hz)

/-- The descended map is independent of the choice of representative. -/
def Projection.lower (φ : annihilator W G) : H →ₗ[R] W :=
  (p.factors W φ).choose

/-- Evaluate a descended functional on a representative. -/
theorem Projection.lower_apply (φ : annihilator W G) (z : Z) :
    p.lower W φ (p.q z) = φ.val z.val :=
  DFunLike.congr_fun (p.factors W φ).choose_spec z

/-- This descent is linear in the functional. -/
def Projection.descend : annihilator W G →ₗ[R] (H →ₗ[R] W) where
  toFun := p.lower W
  map_add' φ ψ := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := p.onto x
    simp only [LinearMap.add_apply, Projection.lower_apply]
    rfl
  map_smul' c φ := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := p.onto x
    simp only [LinearMap.smul_apply, Projection.lower_apply, RingHom.id_apply]
    rfl

end SHIGURE.Ariadne.Freeze
