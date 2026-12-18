import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtQuotient

/-! # Change of coefficients on the cokernel of Lemma C.1 (Theorem 12.16) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Conormal
variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  (P : Extension.{u} k A)
  {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]

/-- Changing coefficients preserves corrections because the same
functional may be postcomposed before taking the differential. -/
def change (f : M →ₗ[A] N) : Conormal.Obstruction P M →ₗ[A] Conormal.Obstruction P N :=
  (LinearMap.range (dual P M)).mapQ (LinearMap.range (dual P N))
    (f.compRight A) (by
      rintro _ ⟨g,rfl⟩
      exact ⟨f.comp g,rfl⟩)

/-- The change of coefficients preserves the sign of the residual. -/
theorem change_apply (f : M →ₗ[A] N) (g : P.Cotangent →ₗ[A] M) :
    change P f (obstruction P M g) = obstruction P N (f.comp g) := rfl

/-- A coefficient isomorphism gives an isomorphism on obstruction spaces. -/
def transport (f : M ≃ₗ[A] N) : Conormal.Obstruction P M ≃ₗ[A] Conormal.Obstruction P N :=
  LinearEquiv.ofLinear (change P f.toLinearMap) (change P f.symm.toLinearMap)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨g,rfl⟩ := obstruction_surjective N P x
      rw [LinearMap.comp_apply,change_apply,change_apply,LinearMap.id_apply]
      exact congrArg _ (LinearMap.ext fun y => f.apply_symm_apply (g y)))
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨g,rfl⟩ := obstruction_surjective M P x
      rw [LinearMap.comp_apply,change_apply,change_apply,LinearMap.id_apply]
      exact congrArg _ (LinearMap.ext fun y => f.symm_apply_apply (g y)))

/-- Replacing coefficients commutes with replacing polynomial generators. -/
theorem natural {Q : Extension.{u} k A} (u : P.Hom Q) (f : M ≃ₗ[A] N)
    (x : Conormal.Obstruction Q M) :
    transport P f (pull M u x) = pull N u (transport Q f x) := by
  obtain ⟨g,rfl⟩ := obstruction_surjective M Q x
  rfl

end SHIGURE.Mixed
