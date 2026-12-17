import Formal.SHIGURE.Part4.Ariadne.ClassifyDifference
import Mathlib.Algebra.AddTorsor.Defs

/-! # From differences of lifts to the torsor of §12.4

## Implementation notes

The affine calculation supplies an additive difference on objects, detects
arrows by its zero class and realizes each class from any object. Passing to
the isomorphism setoid retains the identifications made by vertex comparisons.
Acting on the raw solution set would lose those identifications. Inverting the
difference at the point being translated avoids choosing a distinguished lift.
-/

noncomputable section
namespace SHIGURE.AffineReduction.Difference
open CategoryTheory
universe u v w

/-- The isomorphism classes of the groupoid in the classification of §12.4. -/
abbrev Components (X : Type u) [Groupoid.{v} X] := Quotient (isIsomorphicSetoid X)

variable {X : Type u} [Groupoid.{v} X] {A : Type w} [AddCommGroup A]

/-- Project an object to its class under the allowed comparisons. -/
def component (x : X) : Components X := Quotient.mk _ x

variable (gap : X → X → A) (add : ∀ x y z, gap x y + gap y z = gap x z)
  (zero : ∀ x y, gap x y = 0 ↔ Nonempty (y ⟶ x))
  (onto : ∀ y, Function.Surjective (fun x => gap x y))

include zero in
/-- The arrow criterion identifies equality of components with vanishing of the gap. -/
theorem component_eq (x y : X) : component x = component y ↔ gap x y = 0 := by
  rw [zero, eq_comm]
  exact Quotient.eq.trans Groupoid.isIsomorphic_iff_nonempty_hom

/-- Additivity makes the difference independent of both representatives. -/
def diff (a b : Components X) : A :=
  Quotient.liftOn₂ a b gap (by
    intro x y z t hx hy
    have u := (component_eq gap zero x z).mp (Quotient.sound hx)
    have v := (component_eq gap zero y t).mp (Quotient.sound hy)
    have e := (add x y t).trans (add x z t).symm
    rwa [u, v, add_zero, zero_add] at e)

/-- Compute the signed class difference on actual objects. -/
theorem diff_component (x y : X) :
    diff gap add zero (component x) (component y) = gap x y := rfl

/-- Additivity descends to all triples of components. -/
theorem diff_add (a b c : Components X) :
    diff gap add zero a b + diff gap add zero b c = diff gap add zero a c :=
  Quotient.inductionOn₃ a b c add

/-- A difference of classes vanishes exactly on the diagonal. -/
theorem diff_zero_iff (a b : Components X) :
    diff gap add zero a b = 0 ↔ a = b :=
  Quotient.inductionOn₂ a b fun x y => (component_eq gap zero x y).symm

include onto in
/-- Realizing every gap on objects yields a bijection on isomorphism classes. -/
theorem diff_bijective (b : Components X) :
    Function.Bijective (fun a => diff gap add zero a b) := by
  constructor
  · intro x y h
    have e := diff_add gap add zero x y b
    rw [show diff gap add zero x b = diff gap add zero y b from h, add_eq_right] at e
    exact (diff_zero_iff gap add zero x y).mp e
  · induction b using Quotient.inductionOn with
    | _ y =>
      intro k
      obtain ⟨x, hx⟩ := onto y k
      exact ⟨component x, hx⟩

/-- Translate from a component by inverting its difference bijection. -/
def shift (k : A) (b : Components X) : Components X :=
  (Equiv.ofBijective _ (diff_bijective gap add zero onto b)).symm k

/-- The translated component realizes the prescribed class. -/
theorem diff_shift (k : A) (b : Components X) :
    diff gap add zero (shift gap add zero onto k b) b = k :=
  (Equiv.ofBijective _ (diff_bijective gap add zero onto b)).apply_symm_apply k

/-- Translation by the difference recovers the target component. -/
theorem shift_diff (a b : Components X) :
    shift gap add zero onto (diff gap add zero a b) b = a :=
  (Equiv.ofBijective _ (diff_bijective gap add zero onto b)).symm_apply_apply a

/-- The torsor of §12.4 requires nonemptiness only to supply a point. -/
def torsor (hne : Nonempty X) : AddTorsor A (Components X) where
  nonempty := hne.map component
  vadd := shift gap add zero onto
  vsub := diff gap add zero
  zero_vadd a := (diff_zero_iff gap add zero _ _).mp (diff_shift gap add zero onto 0 a)
  add_vadd k l a := by
    apply (diff_bijective gap add zero onto a).injective
    change diff gap add zero (shift gap add zero onto (k + l) a) a =
      diff gap add zero (shift gap add zero onto k (shift gap add zero onto l a)) a
    rw [diff_shift, ← diff_add gap add zero _ (shift gap add zero onto l a) a,
      diff_shift, diff_shift]
  vsub_vadd' := shift_diff gap add zero onto
  vadd_vsub' := diff_shift gap add zero onto

/-- Torsor subtraction reads the original gap in target-source order. -/
theorem torsor_vsub (hne : Nonempty X) (x y : X) :
    (torsor gap add zero onto hne).vsub (component x) (component y) = gap x y := rfl

/-- The gap from an object to another translates their actual isomorphism classes. -/
theorem torsor_vadd_gap (hne : Nonempty X) (x y : X) :
    (torsor gap add zero onto hne).vadd (gap x y) (component y) = component x :=
  shift_diff gap add zero onto (component x) (component y)

end SHIGURE.AffineReduction.Difference
