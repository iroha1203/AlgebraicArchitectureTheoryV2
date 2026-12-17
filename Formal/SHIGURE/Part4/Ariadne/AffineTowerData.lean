import Formal.SHIGURE.Part4.Ariadne.ReferenceTransport
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-! # All invertible affine maps as the arrows of Theorem 11.13

## Implementation notes

Use mathlib's group of affine automorphisms on the vector space
itself and its linear part homomorphism. Composition in the
one-object category reads in travel order. The bottom category
has one object and only its identity.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]

/-- The projection of Theorem 11.13 forgets only the translation. -/
def linear (k : Type u) (A : Type v) [Field k] [AddCommGroup A] [Module k A] :
    SingleObj (A ≃ᵃ[k] A) ⥤ SingleObj (A ≃ₗ[k] A) :=
  SingleObj.mapHom _ _ AffineEquiv.linearHom

/-- The second projection in Theorem 11.13. -/
def terminal (k : Type u) (A : Type v) [Field k] [AddCommGroup A] [Module k A] :
    SingleObj (A ≃ₗ[k] A) ⥤ Discrete Unit :=
  (Functor.const _).obj ⟨()⟩

/-- The unique object in the top category. -/
abbrev point (k : Type u) (A : Type v) [Field k] [AddCommGroup A] [Module k A] :=
  SingleObj.star (A ≃ᵃ[k] A)

/-- Read the actual functor on an affine operation. -/
theorem linear_map (g : A ≃ᵃ[k] A) :
    (linear k A).map (show point k A ⟶ point k A from g) = g.linear := rfl

/-- Every invertible linear map is attained by the first projection. -/
theorem onto (M : A ≃ₗ[k] A) :
    ∃ g : point k A ⟶ point k A, (linear k A).map g = M :=
  ⟨M.toAffineEquiv, rfl⟩

/-- The full upper fiber includes every affine map because the
composite functor has constant value at the terminal object. -/
def upper (g : A ≃ᵃ[k] A) : Vertical (linear k A ⋙ terminal k A) (point k A) :=
  ⟨asIso (show point k A ⟶ point k A from g), Aut.ext rfl⟩

/-- The underlying operation is unchanged by passage to the fiber. -/
theorem arrow_upper (g : A ≃ᵃ[k] A) : arrow (upper g) = g := rfl

/-- Translation by a vector, as an actual affine equivalence. -/
def shift (k : Type u) [Field k] [Module k A] (a : A) : A ≃ᵃ[k] A :=
  AffineEquiv.constVAdd k A a

/-- The translation has identity linear part. -/
theorem shift_linear (a : A) : (shift k a).linear = 1 := rfl

/-- Explicit action of a translation on every input. -/
theorem shift_apply (a x : A) : shift k a x = a + x := rfl

/-- Translation as a member of the actual first vertical group. -/
def translate (k : Type u) [Field k] [Module k A] (a : A) : Vertical (linear k A) (point k A) :=
  ⟨(upper (shift k a)).val, Aut.ext rfl⟩

/-- The vertical embedding keeps the original affine translation. -/
theorem arrow_translate (a : A) : arrow (translate k a) = shift k a := rfl

end SHIGURE.Ariadne.AffineTower
