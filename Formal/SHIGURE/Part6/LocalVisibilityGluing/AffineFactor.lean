import Formal.SHIGURE.Part6.LocalVisibilityGluing.AffineVisibility
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The affine factor on the public image

Theorem 20.19, existence, formula and uniqueness.

## Implementation notes

The first isomorphism theorem identifies the actual linear image with
the quotient by the kernel. This avoids a splitting assumption on a
submodule over a general ring. Translation is an equivalence of the two
underlying image types, leaving no choice of values outside the image.
-/

namespace SHIGURE.LocalVisibility

universe r t x o z
variable {R : Type r} [CommRing R]
variable {T : Type t} [AddCommGroup T] [Module R T]
variable {X : Type x} [AddCommGroup X] [Module R X]
variable {O : Type o} [AddCommGroup O] [Module R O]
variable {Z : Type z} [AddCommGroup Z] [Module R Z]

section Linear

variable (B : T →ₗ[R] O) (L : T →ₗ[R] Z) (h : LinearMap.ker B ≤ LinearMap.ker L)

/-- The linear factor of Theorem 20.19 obtained from the quotient map
associated to the kernel inclusion. -/
noncomputable def linearFactor : LinearMap.range B →ₗ[R] Z :=
  ((LinearMap.ker B).liftQ L h).comp B.quotKerEquivRange.symm.toLinearMap

/-- Formula on a parameter representative, valid also with redundant parameters. -/
theorem linearFactor_apply (t : T) : linearFactor B L h (B.rangeRestrict t) = L t := by
  change (LinearMap.ker B).liftQ L h (B.quotKerEquivRange.symm ⟨B t, _⟩) = L t
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- Theorem 20.19. Every value of the linear factor is forced by the
displayed formula on the actual image. -/
theorem existsUnique_linearFactor (hker : LinearMap.ker B ≤ LinearMap.ker L) :
    ∃! φ : LinearMap.range B →ₗ[R] Z, ∀ t, φ (B.rangeRestrict t) = L t := by
  refine ⟨linearFactor B L hker, linearFactor_apply B L hker, ?_⟩
  intro φ hφ
  apply LinearMap.ext
  intro y
  obtain ⟨t, rfl⟩ := B.surjective_rangeRestrict y
  exact (hφ t).trans (linearFactor_apply B L hker t).symm

end Linear

variable (x₀ : X) (A : T →ₗ[R] X) (B : X →ₗ[R] O)

/-- Translation by the public value of the reference state identifies the
linear image with the actual public image of the affine family. -/
def publicTranslation : LinearMap.range (B.comp A) ≃ Set.range (reading x₀ A B) where
  toFun y := ⟨B x₀ + y.val, by
    rw [range_reading]
    obtain ⟨t, ht⟩ := y.property
    exact ⟨t, congrArg (B x₀ + ·) ht⟩⟩
  invFun y := ⟨y.val - B x₀, by
    have hy := (Set.ext_iff.mp (range_reading x₀ A B) y.val).mp y.property
    obtain ⟨t, ht⟩ := hy
    exact ⟨t, by rw [← ht, add_sub_cancel_left]⟩⟩
  left_inv y := Subtype.ext (add_sub_cancel_left _ _)
  right_inv y := Subtype.ext (by change B x₀ + (y.val - B x₀) = y.val; rw [add_comm, sub_add_cancel])

/-- The forward translation adds the actual public base point. -/
theorem publicTranslation_apply (y : LinearMap.range (B.comp A)) :
    (publicTranslation x₀ A B y).val = B x₀ + y.val := rfl

/-- Translation of a public direction recovers the public value of the
corresponding translated state. -/
theorem publicTranslation_point (t : T) :
    publicTranslation x₀ A B ((B.comp A).rangeRestrict t) =
      Set.rangeFactorization (reading x₀ A B) (point x₀ A t) :=
  Subtype.ext (reading_point x₀ A B t).symm

variable (L : X →ₗ[R] Z) (c : Z)
variable (h : LinearMap.ker (B.comp A) ≤ LinearMap.ker (L.comp A))

/-- The actual affine decoder of Theorem 20.19. -/
noncomputable def decode (y : Set.range (reading x₀ A B)) : Z :=
  L x₀ - c + linearFactor (B.comp A) (L.comp A) h ((publicTranslation x₀ A B).symm y)

/-- Theorem 20.19. The decoder has the stated affine formula on every
translated element of the linear image. -/
theorem decode_translate (y : LinearMap.range (B.comp A)) :
    decode x₀ A B L c h (publicTranslation x₀ A B y) =
      L x₀ - c + linearFactor (B.comp A) (L.comp A) h y := by
  rw [decode, Equiv.symm_apply_apply]

/-- Theorem 20.19. The decoder recovers the full residual at every
candidate, including the constant term. -/
theorem decode_factorization :
    residual x₀ A L c = decode x₀ A B L c h ∘ Set.rangeFactorization (reading x₀ A B) := by
  funext x
  obtain ⟨t, rfl⟩ := point_surjective x₀ A x
  rw [Function.comp_apply, ← publicTranslation_point, decode_translate, linearFactor_apply,
    residual_point]

/-- Any decoder with the required factorization agrees with this formula. -/
theorem decode_unique (f : Set.range (reading x₀ A B) → Z)
    (hf : residual x₀ A L c = f ∘ Set.rangeFactorization (reading x₀ A B)) :
    f = decode x₀ A B L c h :=
  (Visible.unique ⟨f, hf⟩).unique hf (decode_factorization x₀ A B L c h)

end SHIGURE.LocalVisibility
