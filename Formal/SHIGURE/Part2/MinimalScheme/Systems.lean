import Formal.SHIGURE.Part2.Minimal.TypedWords
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Input, operation, and observation sheaves on a scheme

Setting 23.7 supplies actual module sheaves, fixed free input and output
sheaves, and named unary linear operations. Typed words are the existing
paths before quotienting by Laws, and evaluate to actual sheaf morphisms.

## Implementation notes

The free coordinate sheaf is mathlib's coproduct of copies of the
structure module, indexed by a universe lift of `Fin n`. The lift only
aligns the index universe with that of the scheme. We use `Scheme.Modules` directly, so restriction and
pullback are the existing module-sheaf functors. Local freeness, specified
rank, Laws, and minimality are properties of this data for later layers.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory
open SHIGURE.Minimal

noncomputable section

universe u

variable {S : Type u} (X : Scheme.{u}) (Op : S → S → Type u)

/-- The fixed coordinate sheaf in Setting 23.7 is mathlib's free structure-module sheaf. -/
abbrev freeModule (n : ℕ) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n))

/-- The actual sheaf maps of an input-operation-observation system in Setting 23.7. -/
structure LinearSystem (p q : S → ℕ) where
  carrier : S → X.Modules
  input : ∀ s, freeModule X (p s) ⟶ carrier s
  operation : ∀ {s t}, Op s t → (carrier s ⟶ carrier t)
  observe : ∀ s, carrier s ⟶ freeModule X (q s)

variable {X Op} {p q : S → ℕ}

/-- Evaluate an existing typed word by composing its actual sheaf operations. -/
def evaluate (A : LinearSystem X Op p q) {s t : S} (w : Word Op s t) :
    A.carrier s ⟶ A.carrier t := by
  induction w with
  | nil => exact 𝟙 _
  | snoc w e ih => exact ih ≫ A.operation e

/-- The empty word is the identity of the actual carrier sheaf. -/
@[simp] theorem evaluate_nil (A : LinearSystem X Op p q) (s : S) :
    evaluate A (Word.nil s) = 𝟙 (A.carrier s) := rfl

/-- Appending an operation composes its actual sheaf morphism after the previous word. -/
@[simp] theorem evaluate_snoc (A : LinearSystem X Op p q)
    {s t v : S} (w : Word Op s t) (e : Op t v) :
    evaluate A (Word.snoc w e) = evaluate A w ≫ A.operation e := rfl

end

end SHIGURE.MinimalScheme
