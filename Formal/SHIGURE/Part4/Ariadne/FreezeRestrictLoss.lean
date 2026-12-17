import Formal.SHIGURE.Part4.Ariadne.FreezeRestrictExact

/-! # The dual of the lost classes in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {R : Type*} [CommRing R] {V H : Type*} (W : Type*)
  [AddCommGroup V] [AddCommGroup H] [AddCommGroup W]
  [Module R V] [Module R H] [Module R W] {G Z : Submodule R V}
variable {U : Submodule R V} {T : Type*} [AddCommGroup T] [Module R T]
  (p : Projection G Z H) (s : Projection (G ⊓ U) (Z ⊓ U) T)
  (j : T →ₗ[R] H) (e : ∀ x : ↥(Z ⊓ U), j (s.q x) = p.q ⟨x.val,x.property.1⟩)

/-- Restriction to T kills exactly the functionals that descend to H / j(T). -/
theorem quotient_range :
    (pull W j.range.mkQ).range = (pull W j).ker := by
  ext φ
  rw [descends W _ j.range.mkQ_surjective, Submodule.ker_mkQ, LinearMap.mem_ker, pull_zero]

variable (h : ∀ P : Submodule R V, Function.Surjective (pull W P.subtype))

/-- Identify the supported quotient with the dual of the classes lost
when freezing the remaining edges. -/
def Projection.lostDual
    (k : ∀ P : Submodule R H, Function.Surjective (pull W P.subtype))
    (hj : Function.Injective j) : lost W G Z U ≃ₗ[R] ((H ⧸ j.range) →ₗ[R] W) :=
  (LinearEquiv.ofInjective _ (p.into_injective W U)).trans
    ((LinearEquiv.ofEq _ _ ((p.sequence W s j e h k hj).2.1.linearMap_ker_eq.symm.trans
      (quotient_range W j).symm)).trans
        (LinearEquiv.ofInjective _ (pull_injective W _ j.range.mkQ_surjective)).symm)

/-- Evaluate the comparison on representatives of both quotients. -/
theorem Projection.lostDual_apply
    (k : ∀ P : Submodule R H, Function.Surjective (pull W P.subtype))
    (hj : Function.Injective j) (φ : supported W G U) (z : Z) :
    p.lostDual W s j e h k hj (Submodule.Quotient.mk φ) (j.range.mkQ (p.q z)) =
      φ.val z.val := by
  let b := LinearEquiv.ofInjective _ (pull_injective W _ j.range.mkQ_surjective)
  let y := LinearEquiv.ofEq _ _ ((p.sequence W s j e h k hj).2.1.linearMap_ker_eq.symm.trans
    (quotient_range W j).symm)
    (LinearEquiv.ofInjective _ (p.into_injective W U) (Submodule.Quotient.mk φ))
  have hy := congrArg Subtype.val (b.apply_symm_apply y)
  exact (DFunLike.congr_fun hy (p.q z)).trans (p.into_apply W φ z)

/-- Each term in the small-scope quotient is a sum of annihilators.
In particular, both the numerator and denominator acquire the frozen summand. -/
theorem sums (G Z U : Submodule R V)
    (h : ∀ P : Submodule R V, Function.Surjective (pull W P.subtype)) :
    annihilator W (G ⊓ U) = annihilator W G ⊔ annihilator W U ∧
    annihilator W (Z ⊓ U) = annihilator W Z ⊔ annihilator W U :=
  ⟨ann_inf W G U h,ann_inf W Z U h⟩

/-- The quotient formula for the target dual, now with the two sums. -/
def Projection.smallDual :
    (↥(annihilator W G ⊔ annihilator W U) ⧸
      (annihilator W Z ⊔ annihilator W U).comap
        (annihilator W G ⊔ annihilator W U).subtype) ≃ₗ[R] (T →ₗ[R] W) := by
  rw [← ann_inf W G U h, ← ann_inf W Z U h]
  exact s.dual W (h _)

end SHIGURE.Ariadne.Freeze
