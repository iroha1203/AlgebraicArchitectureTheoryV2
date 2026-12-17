import Formal.SHIGURE.Part4.Ariadne.FreezeRestrictRange

/-! # The dual short exact sequence in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {R : Type*} [CommRing R] {V H : Type*} (W : Type*)
  [AddCommGroup V] [AddCommGroup H] [AddCommGroup W]
  [Module R V] [Module R H] [Module R W] {G Z : Submodule R V}
variable {U : Submodule R V} {T : Type*} [AddCommGroup T] [Module R T]
  (p : Projection G Z H) (s : Projection (G ⊓ U) (Z ⊓ U) T)
  (j : T →ₗ[R] H) (e : ∀ x : ↥(Z ⊓ U), j (s.q x) = p.q ⟨x.val,x.property.1⟩)

/-- Supported dual cycles modulo supported dual coboundaries. -/
abbrev lost (G Z U : Submodule R V) :=
  supported W G U ⧸ (supported W Z U).comap (supported W G U).subtype

variable (h : ∀ P : Submodule R V, Function.Surjective (pull W P.subtype))

/-- The class of a supported dual cycle specifies an element of the dual of H. -/
def Projection.into (U : Submodule R V) : lost W G Z U →ₗ[R] (H →ₗ[R] W) :=
  (p.frozenMap W U).range.subtype.comp
    ((p.frozenMap W U).quotKerEquivRange.toLinearMap.comp
      (Submodule.quotEquivOfEq _ _ (p.frozen_ker W U).symm).toLinearMap)

/-- On closed corrections the first arrow evaluates the original functional. -/
theorem Projection.into_apply (φ : supported W G U) (z : Z) :
    p.into W U (Submodule.Quotient.mk φ) (p.q z) = φ.val z.val :=
  p.frozen_apply W φ z

/-- No nonzero supported class disappears in the dual of H. -/
theorem Projection.into_injective (U : Submodule R V) : Function.Injective (p.into W U) :=
  Subtype.val_injective.comp ((p.frozenMap W U).quotKerEquivRange.injective.comp
    (Submodule.quotEquivOfEq _ _ (p.frozen_ker W U).symm).injective)

/-- Extension from the range gives surjectivity along any injective map. -/
theorem pull_onto
    (k : ∀ P : Submodule R H, Function.Surjective (pull W P.subtype))
    (hj : Function.Injective j) : Function.Surjective (pull W j) := by
  intro ψ
  let b := LinearEquiv.ofInjective j hj
  obtain ⟨φ,hφ⟩ := k j.range (ψ.comp b.symm.toLinearMap)
  refine ⟨φ,LinearMap.ext fun t => ?_⟩
  exact (DFunLike.congr_fun hφ (b t)).trans (congrArg ψ (b.symm_apply_apply t))

include e h in
/-- Exactness for the actual inclusion and the supported left term. -/
theorem Projection.sequence
    (k : ∀ P : Submodule R H, Function.Surjective (pull W P.subtype))
    (hj : Function.Injective j) :
    Function.Injective (p.into W U) ∧
      Function.Exact (p.into W U) (pull W j) ∧ Function.Surjective (pull W j) := by
  refine ⟨p.into_injective W U, LinearMap.exact_iff.mpr ?_, pull_onto W j k hj⟩
  rw [← p.frozen_range W s j e h]
  unfold Projection.into
  rw [LinearMap.range_comp_of_range_eq_top _ (by
    exact LinearMap.range_eq_top.mpr
      ((p.frozenMap W U).quotKerEquivRange.surjective.comp
        (Submodule.quotEquivOfEq _ _ (p.frozen_ker W U).symm).surjective)),
    Submodule.range_subtype]

end SHIGURE.Ariadne.Freeze
