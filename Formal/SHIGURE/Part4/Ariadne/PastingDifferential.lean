import Formal.SHIGURE.Part4.Ariadne.PastingScript
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Hom.Basic

/-! # The second differential and closure of the actual defect in Lemma 11.3

## Implementation notes

The differential uses only the selection and typed presentation, while
the cocycle is computed from the specified face comparisons. Its
closure follows by applying the two actual comparison equations to
the common initial path and cancelling the common final path.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Selection

/-- The face cochains of Construction 11.2. -/
abbrev C2 (R : Selection p q X) (K : Cells V) := ∀ f : K.F, R.A (K.tgt f)

/-- The cochains on three-cells, valued at their terminal vertices. -/
abbrev C3 (R : Selection p q X) (K : Cells V) := ∀ g : K.G, R.A (K.finish g)

end Selection

namespace Frame
variable {K : Cells V} {R : Selection p q X} {a b : Path x y}

/-- The signed weight of a single step is additive. -/
theorem weight_add (d d' : R.C2 K) (e : Step K.toFaces a b) :
    weight R (K := K) (d + d') e = weight R (K := K) d e + weight R (K := K) d' e := by
  cases e <;> simp [weight, map_add, add_comm]

/-- The linear combination of transported values along a script,
defined already for abelian groups. -/
def sum (R : Selection p q X) {K : Cells V} (c : Script K.toFaces a b) :
    R.C2 K →+ R.A y where
  toFun d := total R (K := K) d c
  map_zero' := by
    induction c with
    | nil => rfl
    | cons c e ih =>
      rw [total, ih, zero_add]
      change Step K.toFaces _ _ at e
      cases e <;> simp [weight]
  map_add' d d' := by
    induction c with
    | nil => exact (zero_add _).symm
    | cons c e ih =>
      rw [total, total, total, ih, weight_add, add_add_add_comm]

/-- The group homomorphism evaluates to the recursively calculated sum. -/
theorem sum_apply (c : Script K.toFaces a b) (d : R.C2 K) :
    sum R c d = total R (K := K) d c := rfl

end Frame

namespace Selection
/-- The difference of the two sums in Construction 11.2. -/
def d2 (R : Selection p q X) (K : Cells V) : R.C2 K →+ R.C3 K where
  toFun d g := Frame.sum R (K.upper g) d - Frame.sum R (K.lower g) d
  map_zero' := by funext g; simp
  map_add' d d' := by funext g; simp only [map_add, Pi.add_apply, add_sub_add_comm]

/-- Evaluate the second differential at a named three-cell. -/
theorem d2_apply {K : Cells V} {R : Selection p q X} (d : R.C2 K) (g : K.G) :
    R.d2 K d g = Frame.sum R (K.upper g) d - Frame.sum R (K.lower g) d := rfl

end Selection
end SHIGURE.Ariadne
