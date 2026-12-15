import Formal.SHIGURE.Part4.HomologicalFoundations.SquareKernel
import Mathlib.Algebra.AddTorsor.Defs

/-!
# The torsor of scheme-point lifts in Theorem 12.2

Implementation notes. The reduced point gives the action of A on the
conormal module of the extension. Using this module keeps one coefficient
type for all lifts. Using the kernel with a scalar action induced by a
chosen lift would require transporting the action when changing lifts.
The map `includeCoeff` computes both operations in the original ring.
-/

noncomputable section
namespace SHIGURE.SquareZero
open Algebra Algebra.Extension

universe u
variable {k R A : Type u} [CommRing k] [CommRing A] [CommRing R]
  [Algebra k R] [Algebra k A] [Algebra A R]
  {E : Extension.{u} k R} (h : E.ker ^ 2 = ⊥)

/-- In Setting 12.1 any lift computes the action through the reduced point. -/
theorem includeCoeff_lift_smul (f : Lift A E) (a : A) (m : E.Cotangent) :
    includeCoeff h (a • m) = f.val a * includeCoeff h m := by
  change includeCoeff h (algebraMap A R a • m) = _
  rw [← f.property a, includeCoeff_smul]

/-- The common reduction puts the pointwise difference in the kernel.
This gives the linear map underlying the derivation of Theorem 12.2. -/
private def differenceLinear (f g : Lift A E) : A →ₗ[k] E.Cotangent :=
  (Cotangent.mk (P := E)).restrictScalars k ∘ₗ
    (f.val.toLinearMap - g.val.toLinearMap).codRestrict (E.ker.restrictScalars k) (by
      intro a
      change algebraMap E.Ring R (f.val a - g.val a) = 0
      rw [map_sub, f.property, g.property, sub_self])

/-- Recover the difference before passing to the conormal module in Theorem 12.2. -/
private theorem includeCoeff_differenceLinear (f g : Lift A E) (a : A) :
    includeCoeff h (differenceLinear f g a) = f.val a - g.val a :=
  includeCoeff_mk h _

/-- Theorem 12.2. The two lifts compute the same scalar action, so the
two terms of the Leibniz rule may use different representatives. -/
def difference (f g : Lift A E) : Derivation k A E.Cotangent where
  toLinearMap := differenceLinear f g
  map_one_eq_zero' := by
    apply includeCoeff_injective h
    rw [includeCoeff_differenceLinear, map_one, map_one, sub_self, map_zero]
  leibniz' a b := by
    apply includeCoeff_injective h
    rw [map_add, includeCoeff_lift_smul h f a, includeCoeff_lift_smul h g b,
      includeCoeff_differenceLinear, includeCoeff_differenceLinear, includeCoeff_differenceLinear,
      map_mul, map_mul, mul_sub, mul_sub, mul_comm (g.val b) (f.val a),
      mul_comm (g.val b) (g.val a), sub_add_sub_cancel]

/-- The sign convention for the derivation in Theorem 12.2 is target minus source. -/
theorem includeCoeff_difference (f g : Lift A E) (a : A) :
    includeCoeff h (difference h f g a) = f.val a - g.val a :=
  includeCoeff_differenceLinear h f g a

/-- Theorem 12.2. Translating a lift by a derivation preserves products
because all products of two corrections vanish. -/
def translate (D : Derivation k A E.Cotangent) (f : Lift A E) : Lift A E :=
  ⟨{ toFun a := f.val a + includeCoeff h (D a)
     map_zero' := by rw [map_zero, D.map_zero, map_zero, add_zero]
     map_one' := by rw [map_one, D.map_one_eq_zero, map_zero, add_zero]
     map_add' a b := by rw [map_add, D.map_add, map_add, add_add_add_comm]
     map_mul' a b := by
       rw [map_mul, D.leibniz, map_add, includeCoeff_lift_smul h f a,
         includeCoeff_lift_smul h f b, add_mul, mul_add, mul_add, coeff_mul,
         add_zero, mul_comm (includeCoeff h (D a)), add_assoc]
     commutes' r := by rw [f.val.commutes, D.map_algebraMap, map_zero, add_zero] },
   fun a => by
     change algebraMap E.Ring R (f.val a + includeCoeff h (D a)) = _
     rw [map_add, f.property, reduce_coeff, add_zero]⟩

/-- Evaluation formula for translating a scheme-point lift in Theorem 12.2. -/
theorem translate_apply (D : Derivation k A E.Cotangent) (f : Lift A E) (a : A) :
    (translate h D f).val a = f.val a + includeCoeff h (D a) := rfl

/-- Theorem 12.2. Nonemptiness is used only to supply a point of the torsor.
Its two operations are independent of any choice of origin. -/
def liftTorsor (hne : Nonempty (Lift A E)) : AddTorsor (Derivation k A E.Cotangent) (Lift A E) where
  nonempty := hne
  vadd := translate h
  vsub := difference h
  zero_vadd f := by
    change translate h 0 f = f
    refine Subtype.ext (AlgHom.ext fun a => ?_)
    rw [translate_apply, Derivation.zero_apply, map_zero, add_zero]
  add_vadd D F f := by
    change translate h (D + F) f = translate h D (translate h F f)
    refine Subtype.ext (AlgHom.ext fun a => ?_)
    rw [translate_apply, translate_apply, translate_apply, Derivation.add_apply,
      map_add, add_assoc, add_comm (includeCoeff h (D a))]
  vsub_vadd' f g := by
    change translate h (difference h f g) g = f
    refine Subtype.ext (AlgHom.ext fun a => ?_)
    rw [translate_apply, includeCoeff_difference, add_comm, sub_add_cancel]
  vadd_vsub' D f := by
    change difference h (translate h D f) f = D
    refine Derivation.ext fun a => includeCoeff_injective h ?_
    rw [includeCoeff_difference, translate_apply, add_sub_cancel_left]

/-- Theorem 12.2. Whenever a lift exists, derivations act freely and
transitively by pointwise correction in the square-zero extension. -/
theorem lift_torsor (hne : Nonempty (Lift A E)) :
    ∃ T : AddTorsor (Derivation k A E.Cotangent) (Lift A E),
      (∀ D f a, (T.vadd D f).val a = f.val a + includeCoeff h (D a)) ∧
      (∀ f g a, includeCoeff h (T.vsub f g a) = f.val a - g.val a) :=
  ⟨liftTorsor h hne, translate_apply h, includeCoeff_difference h⟩

end SHIGURE.SquareZero
