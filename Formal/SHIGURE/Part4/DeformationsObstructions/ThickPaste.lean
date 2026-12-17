import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSuffix
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickScript

/-! # Actual comparison isomorphisms on oriented rewrites

## Implementation notes

Each step acts on the target of the full path. The prefix changes the
input to the comparison and the suffix conjugates the comparison itself.
Defining coherence by equality of these composites lets us derive the
coefficient equation without assuming the signed sum formula.
-/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
universe r s
variable (K : Cells.{w,t,r,s} V)
variable (T : Type u) [CommRing T] [Algebra k T]

variable (f : P.Family T) (c : (P.extend T).C2 K) {a b : Path x y}

/-- Use the inverse comparison for a negative rewrite. -/
def step : Step K.toFaces a b → ((T ⊗[k] P.A y) ≃ᵃ[T] (T ⊗[k] P.A y))
  | .positive i _ r => P.suffix T f r (c i)
  | .negative i _ r => (P.suffix T f r (c i)).symm

/-- Compose the actual comparison isomorphisms in the order of the script. -/
def paste : ∀ {d : Path x y}, Script K.toFaces a d →
    ((T ⊗[k] P.A y) ≃ᵃ[T] (T ⊗[k] P.A y))
  | _, @Quiver.Path.nil _ .(K.toFaces.steps x y) _ => AffineEquiv.refl _ _
  | _, @Quiver.Path.cons _ .(K.toFaces.steps x y) _ _ _ l e =>
    (paste l).trans (P.step K T f c e)

/-- The actual three-cell condition on the lifted face comparisons. -/
def Coherent : Prop :=
  ∀ i, P.paste K T f c (K.upper i) = P.paste K T f c (K.lower i)

/-- The two orientations give the two signs in the second differential. -/
theorem step_apply (e : Step K.toFaces a b) (z : T ⊗[k] P.A y) :
    P.step K T f c e z = (P.extend T).weight K e c + z := by
  cases e with
  | positive i _ r => exact P.suffix_apply T f r (c i) z
  | negative i _ r =>
    apply (P.suffix T f r (c i)).injective
    change P.suffix T f r _ ((P.suffix T f r _).symm z) =
      P.suffix T f r _ (-((P.extend T).carry r (c i)) + z)
    rw [AffineEquiv.apply_symm_apply,suffix_apply,add_neg_cancel_left]

/-- The linear sum computes the composite of an arbitrary sequence of comparisons. -/
theorem paste_apply (l : Script K.toFaces a b) (z : T ⊗[k] P.A y) :
    P.paste K T f c l z = (P.extend T).replay K l c + z := by
  induction l with
  | nil => exact (zero_add z).symm
  | cons l e ih =>
    change P.step K T f c e (P.paste K T f c l z) =
      ((P.extend T).weight K e c + (P.extend T).replay K l c) + z
    rw [step_apply,ih,add_assoc]

end Core

end SHIGURE.AffineReduction
