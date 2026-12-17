import Formal.SHIGURE.Part4.Ariadne.FreezeIntegerExponent
import Formal.SHIGURE.Part4.Ariadne.FreezeRestrictLoss

/-! # The integral short exact sequence for nested scopes -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} {S T : Set L.Candidate} (i : S ⊆ T) (H : Frame K R)

variable {d : ℕ} (a : ∀ x (z : R.A x), d • z = 0)

/-- The left group consists of supported integer-linear dual cycles
modulo supported dual coboundaries. -/
abbrev integralLoss (R : Selection p q X) (d : ℕ) :=
  lost (fractions d) (AddSubgroup.toIntSubmodule (changes L R T))
    (AddSubgroup.toIntSubmodule (closed L R T)) (AddSubgroup.toIntSubmodule (allowed L R i))

/-- The first arrow in the integral dual sequence. -/
def integralInto (d : ℕ) : integralLoss L i R d →ₗ[ℤ] (L.H1 T H →ₗ[ℤ] fractions d) :=
  (whole L H T).into (fractions d) (AddSubgroup.toIntSubmodule (allowed L R i))

include a in
/-- Theorem 11.23 for finite coefficients, expressed in integer-linear maps. -/
theorem integral_sequence :
    Function.Injective (integralInto L i H d) ∧
    Function.Exact (integralInto L i H d) (pull (fractions d) (L.incH1 H i).toIntLinearMap) ∧
    Function.Surjective (pull (fractions d) (L.incH1 H i).toIntLinearMap) :=
  (whole L H T).sequence (fractions d) (smaller L i H) (L.incH1 H i).toIntLinearMap
    (integral_square L i H) (integer_onto (edge_exponent L a T))
    (integer_onto (class_exponent L H a T)) (incH1_injective L H i)

/-- The dual of the actual quotient by the image of the smaller group. -/
def integralLostDual :
    integralLoss L i R d ≃ₗ[ℤ] ((L.H1 T H ⧸ (L.incH1 H i).toIntLinearMap.range) →ₗ[ℤ] fractions d) :=
  (whole L H T).lostDual (fractions d) (smaller L i H) (L.incH1 H i).toIntLinearMap
    (integral_square L i H) (integer_onto (edge_exponent L a T))
    (integer_onto (class_exponent L H a T)) (incH1_injective L H i)

end SHIGURE.Ariadne.Freeze
