import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPair

/-! # Commutative squares of variables and equations in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Ariadne
namespace Two
variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
variable {C : Type u} {D : Type v} [AddCommGroup C] [AddCommGroup D] (g : C →+ D)
  (a : A →+ C) (b : B →+ D)

/-- Project the variables and equations in the respective degrees. -/
def components : ∀ i, terms A B i ⟶ terms C D i
  | 0 => AddCommGrpCat.ofHom (Four.raised.{max u v} a)
  | 1 => AddCommGrpCat.ofHom (Four.raised.{max u v} b)
  | _ + 2 => 𝟙 _

variable (h : ∀ x, g (a x) = b (f x))

include h in
/-- Commutation reduces to evaluating the preservation equation. -/
theorem comm (i : ℕ) :
    components a b i ≫ diff g i = diff f i ≫ components a b (i+1) := by
  match i with
  | 0 => exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
      congrArg ULift.up (h x.down))
  | 1 | _ + 2 => rfl

/-- The induced cochain map from a commuting square. -/
def map : bundle f ⟶ bundle g :=
  CochainComplex.ofHom _ _ (sq f) _ _ (sq g) (components a b) (comm f g a b h)

/-- The cochain map realizes the indicated projections. -/
theorem map_f (i : ℕ) : (map f g a b h).f i = components a b i := rfl

end Two

end SHIGURE.Exhaustion
