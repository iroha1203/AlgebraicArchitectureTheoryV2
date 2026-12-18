import Formal.SHIGURE.Part4.DeformationsObstructions.MultiEvaluation
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Ambient coordinates and algebra points in Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] (S : Generators k A ι)

variable {R : Type u} [CommRing R] [Algebra k R] (g : ι → R)

/-- Equality after evaluation can be tested on the generators of A. -/
theorem on_generators (f : A →ₐ[k] R) (h : ∀ i, f (S.val i) = g i) :
    f.comp (aeval S.val) = aeval g := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,aeval_X,aeval_X,h]

/-- Two points are equal if they agree on the given coordinates. -/
theorem point_ext {f l : A →ₐ[k] R} (h : ∀ i, f (S.val i) = l (S.val i)) : f = l := by
  apply AlgHom.ext
  intro a
  obtain ⟨x,rfl⟩ := S.aeval_val_surjective a
  exact DFunLike.congr_fun ((on_generators S _ f h).trans
    (on_generators S _ l (fun i => rfl)).symm) x

/-- An ambient assignment comes from an actual point of A precisely
when all polynomial relations vanish on it. -/
theorem point_iff :
    (∃ f : A →ₐ[k] R, ∀ i, f (S.val i) = g i) ↔
    ∀ x : S.toExtension.ker, aeval g x.val = 0 := by
  constructor
  · rintro ⟨f,h⟩ x
    rw [← on_generators S g f h,AlgHom.comp_apply,S.aeval_val_eq_zero x.property,map_zero]
  · intro h
    have e : RingHom.ker (aeval (R := k) S.val) ≤ RingHom.ker (aeval (R := k) g) := by
      rw [← S.ker_eq_ker_aeval_val]
      exact fun x hx => h ⟨x,hx⟩
    refine ⟨AlgHom.liftOfSurjective _ S.aeval_val_surjective _ e,fun i => ?_⟩
    simpa only [aeval_X] using
      AlgHom.liftOfSurjective_apply _ S.aeval_val_surjective _ e (X i)

end SHIGURE.Mixed
