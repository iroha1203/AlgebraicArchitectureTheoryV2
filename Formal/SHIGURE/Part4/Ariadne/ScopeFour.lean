import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Group.ULift

/-! # Bundling the four groups of Construction 11.2 in mathlib

## Implementation notes

The four indexing types and the kernel need not be in the same
universe. Lift all groups to a common universe via `AddEquiv.ulift`,
then use mathlib's cochain complex on the natural numbers, with a
trivial group above degree three. No smallness assumption is used.
-/

noncomputable section
namespace SHIGURE.Ariadne.Four
open CategoryTheory
universe s u v w t
variable {A : Type u} {B : Type v} {C : Type w} {D : Type t}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

/-- Transport a homomorphism through the canonical universe equivalences. -/
def raised (f : A →+ B) : ULift.{s} A →+ ULift.{s} B :=
  AddEquiv.ulift.symm.toAddMonoidHom.comp (f.comp AddEquiv.ulift.toAddMonoidHom)

/-- Reading a lifted value gives the original homomorphism. -/
theorem raised_down (f : A →+ B) (x : ULift.{s} A) :
    (raised.{s} f x).down = f x.down := rfl

/-- The original four terms, up to universe equivalence, followed by zero groups. -/
def obj (A : Type u) (B : Type v) (C : Type w) (D : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] :
    ℕ → Ab.{max u v w t}
  | 0 => AddCommGrpCat.of (ULift.{max u v w t} A)
  | 1 => AddCommGrpCat.of (ULift.{max u v w t} B)
  | 2 => AddCommGrpCat.of (ULift.{max u v w t} C)
  | 3 => AddCommGrpCat.of (ULift.{max u v w t} D)
  | _ + 4 => AddCommGrpCat.of PUnit

variable (f : A →+ B) (g : B →+ C) (h : C →+ D)

/-- Put the original differentials in the category of abelian groups. -/
def diff : ∀ n : ℕ, obj A B C D n ⟶ obj A B C D (n + 1)
  | 0 => AddCommGrpCat.ofHom (raised.{max u v w t} f)
  | 1 => AddCommGrpCat.ofHom (raised.{max u v w t} g)
  | 2 => AddCommGrpCat.ofHom (raised.{max u v w t} h)
  | _ + 3 => 0

variable (fg : ∀ a, g (f a) = 0) (gh : ∀ b, h (g b) = 0)

include fg gh in
/-- The two original equations suffice for all degrees of the complex. -/
theorem sq (n : ℕ) : diff f g h n ≫ diff f g h (n + 1) = 0 := by
  match n with
  | 0 => exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => congrArg ULift.up (fg x.down))
  | 1 => exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => congrArg ULift.up (gh x.down))
  | n + 2 => rw [show diff f g h (n + 2 + 1) = 0 from rfl, Limits.comp_zero]

/-- A native mathlib complex with the prescribed differentials. -/
def bundle : CochainComplex Ab.{max u v w t} ℕ :=
  CochainComplex.of _ (diff f g h) (sq f g h fg gh)

/-- The differential in mathlib recovers the given map in every degree. -/
theorem bundle_d (n : ℕ) :
    (bundle f g h fg gh).d n (n + 1) = diff f g h n :=
  CochainComplex.of_d _ _ _ n

end SHIGURE.Ariadne.Four
