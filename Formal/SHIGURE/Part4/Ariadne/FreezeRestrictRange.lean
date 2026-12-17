import Formal.SHIGURE.Part4.Ariadne.FreezeRestrictData

/-! # Identifying the kernel of restriction to the frozen scope -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {R : Type*} [CommRing R] {V H : Type*} (W : Type*)
  [AddCommGroup V] [AddCommGroup H] [AddCommGroup W]
  [Module R V] [Module R H] [Module R W] {G Z : Submodule R V}
variable {U : Submodule R V} {T : Type*} [AddCommGroup T] [Module R T]
  (p : Projection G Z H) (s : Projection (G ⊓ U) (Z ⊓ U) T)
  (j : T →ₗ[R] H) (e : ∀ x : ↥(Z ⊓ U), j (s.q x) = p.q ⟨x.val,x.property.1⟩)

include e in
/-- A class of the full dual vanishes on the smaller scope exactly
when its representative vanishes on the smaller cocycles. -/
theorem Projection.restrict_zero (φ : annihilator W G) :
    pull W j (p.descend W φ) = 0 ↔ φ.val ∈ annihilator W (Z ⊓ U) := by
  rw [mem_ann]
  constructor
  · intro h x hx
    let z : ↥(Z ⊓ U) := ⟨x,hx⟩
    have hz := DFunLike.congr_fun h (s.q z)
    change p.descend W φ (j (s.q z)) = 0 at hz
    rw [e z,p.descend_apply W] at hz
    exact hz
  · intro h
    apply LinearMap.ext
    intro t
    obtain ⟨z,rfl⟩ := s.onto t
    change p.descend W φ (j (s.q z)) = 0
    rw [e z,p.descend_apply W]
    exact h z.property

include e in
/-- Replace an arbitrary representative by one killing U. The removed
summand kills Z, so the same functional on H is retained. -/
theorem Projection.frozen_range
    (h : ∀ P : Submodule R V, Function.Surjective (pull W P.subtype)) :
    (p.frozenMap W U).range = (pull W j).ker := by
  ext ψ
  constructor
  · rintro ⟨φ,rfl⟩
    let v : annihilator W G := ⟨φ.val,φ.property.1⟩
    apply (p.restrict_zero W s j e v).mpr
    exact (mem_ann W _ _).mpr
      (inf_le_right.trans ((mem_ann W U _).mp φ.property.2))
  · intro hψ
    obtain ⟨φ,rfl⟩ := p.surjective W (h Z) ψ
    have hi := (p.restrict_zero W s j e φ).mp hψ
    obtain ⟨g,hg,hφ⟩ := split W Z U h φ.val hi
    have hm : g ∈ annihilator W G :=
      (mem_ann W G _).mpr (p.le.trans ((mem_ann W Z _).mp hg))
    let v : annihilator W G := ⟨g,hm⟩
    have hv : v ∈ (p.descend W).ker := by
      rw [p.descend_ker W]
      exact hg
    refine ⟨⟨φ.val - g, (annihilator W G).sub_mem φ.property hm, hφ⟩, ?_⟩
    change p.descend W (φ - v) = _
    rw [map_sub, show p.descend W v = 0 from hv, sub_zero]

end SHIGURE.Ariadne.Freeze
