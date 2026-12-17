import Formal.SHIGURE.Part4.Ariadne.FreezeQuotData

/-! # Image and kernel of descent to a subquotient -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {R : Type*} [CommRing R] {V H : Type*} (W : Type*)
  [AddCommGroup V] [AddCommGroup H] [AddCommGroup W]
  [Module R V] [Module R H] [Module R W] {G Z : Submodule R V}

variable (p : Projection G Z H)

/-- The representative formula uses exactly the given projection. -/
theorem Projection.descend_apply (φ : annihilator W G) (z : Z) :
    p.descend W φ (p.q z) = φ.val z.val := p.lower_apply W φ z

/-- Extend the pullback of a functional on H to the ambient space. -/
theorem Projection.surjective (h : Function.Surjective (pull W Z.subtype)) :
    Function.Surjective (p.descend W) := by
  intro ψ
  obtain ⟨φ,hφ⟩ := h (pull W p.q ψ)
  have eq (z : Z) : φ z.val = ψ (p.q z) := DFunLike.congr_fun hφ z
  have hG : φ ∈ annihilator W G := by
    apply (mem_ann W G _).mpr
    intro x hx
    let z : Z := ⟨x,p.le hx⟩
    exact (eq z).trans (by rw [(p.zero z).mpr hx, map_zero])
  refine ⟨⟨φ,hG⟩, LinearMap.ext fun x => ?_⟩
  obtain ⟨z,rfl⟩ := p.onto x
  exact (p.descend_apply W _ z).trans (eq z)

/-- The dual cycles that vanish on all closed cochains form the kernel. -/
theorem Projection.descend_ker :
    (p.descend W).ker = (annihilator W Z).comap (annihilator W G).subtype := by
  ext φ
  change p.descend W φ = 0 ↔ φ.val ∈ annihilator W Z
  rw [mem_ann]
  constructor
  · intro h z hz
    exact (p.descend_apply W φ ⟨z,hz⟩).symm.trans (DFunLike.congr_fun h _)
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := p.onto x
    exact (p.descend_apply W φ z).trans (h z.property)

end SHIGURE.Ariadne.Freeze
