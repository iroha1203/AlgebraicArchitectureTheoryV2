import Formal.SHIGURE.Part6.RepairObservation.Conservation.Comparison
import Formal.SHIGURE.Part4.Ariadne.FreezeFieldSequence
import Formal.SHIGURE.Part4.Ariadne.FreezeIntegerSequence

/-! # Supported dual cycles for the middle factor of Theorem 21.17

## Implementation notes

Transpose the identification of the middle factor with the quotient
of cohomology. Composing it with Theorem 11.23 keeps the support
conditions on both the dual cycles and the dual coboundaries.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open CategoryTheory Quiver Freeze
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (S : Set L.Candidate)
variable (H : Frame K R)

/-- For a common exponent, the character group of the middle layer is
the supported quotient in the integral sequence of Theorem 11.23. -/
def groupDual {d : ℕ} (a : ∀ x (z : R.A x), d • z = 0) :
    integralLoss L (Set.subset_univ S) R d ≃ₗ[ℤ] (GroupMiddle L S R →ₗ[ℤ] fractions d) :=
  (integralLostDual L (Set.subset_univ S) H a).trans
    ((groupClass L S H).symm.arrowCongr (LinearEquiv.refl ℤ (fractions d)))

/-- Transport of an integral functional is pullback along the class comparison. -/
theorem groupDual_apply {d : ℕ} (a : ∀ x (z : R.A x), d • z = 0)
    (φ : integralLoss L (Set.subset_univ S) R d) (z : GroupMiddle L S R) :
    groupDual L S H a φ z = integralLostDual L (Set.subset_univ S) H a φ
      (groupClass L S H z) := rfl

variable (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- Over a field the dual of the second successive quotient is the
quotient of supported dual cycles in Theorem 11.23. -/
def fieldDual :
    fieldLoss L (Set.subset_univ S) k lin ≃ₗ[k] (FieldMiddle L S k lin →ₗ[k] k) :=
  (fieldLostDual L (Set.subset_univ S) H k lin).trans
    ((fieldClass L S H k lin).symm.arrowCongr (LinearEquiv.refl k k))

/-- This is the actual pairing, transported by the class comparison. -/
theorem fieldDual_apply (φ : fieldLoss L (Set.subset_univ S) k lin)
    (z : FieldMiddle L S k lin) :
    fieldDual L S H k lin φ z = fieldLostDual L (Set.subset_univ S) H k lin φ
      (fieldClass L S H k lin z) := rfl

end SHIGURE.Ariadne.Conservation
