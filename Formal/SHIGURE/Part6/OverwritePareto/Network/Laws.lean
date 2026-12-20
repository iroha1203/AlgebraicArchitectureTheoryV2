import Formal.SHIGURE.Part6.OverwritePareto.Network.Input

/-! # Actual laws and the replacement equation (21.20)

## Implementation notes

The laws use the functions on the named edges, applied to arbitrary
initial states in travel order. Reducing this evaluation to the path
calculus of Construction 21.1 turns each law into a defect test. The
two subtypes have the same concrete coefficients at every edge.
-/

namespace SHIGURE.Ariadne.Overwrite
open Quiver
universe v w t
variable {V : Type w} [Quiver.{t} V] {A : Type v}

/-- Execute an arbitrary family of edge functions on states along a path. -/
def run (g : Edge V → A → A) {x : V} : ∀ {y : V}, Path x y → A → A
  | _, .nil => id
  | _, @Path.cons _ _ _ y z w e => g ⟨y,z,e⟩ ∘ run g w

/-- Appending an edge evaluates it on the incoming state. -/
theorem run_cons (g : Edge V → A → A) {x y z : V} (w : Path x y) (e : y ⟶ z) (a : A) :
    run g (w.cons e) a = g ⟨y,z,e⟩ (run g w a) := rfl

end SHIGURE.Ariadne.Overwrite

namespace SHIGURE.Ariadne.Network.Primitives
open Quiver
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))
open Overwrite

/-- Execute the actual replacement using the affine path recursion. -/
theorem run_overwrite (a : ↥K → A) (v : P) {x y : V} (w : Path x y) (z : A) :
    run (D.overwrite K a v) w z = evaluate D.M (D.shiftsAfter K a v) w z := by
  induction w with
  | nil => rfl
  | cons w e ih =>
    rw [run_cons, ih]
    rfl

/-- The replacement of (21.18) satisfies every specified face comparison,
tested on the actual composite operations at every initial state. -/
def Laws (a : ↥K → A) (v : P) : Prop :=
  ∀ f x, D.compare v f (run (D.overwrite K a v) (W.left f) x) =
    run (D.overwrite K a v) (W.right f) x

/-- Compare the two evaluated paths of each face, with the actual replacement
shifts substituted. This step does not require equality of the slopes. -/
theorem laws_iff_evaluate (a : ↥K → A) (v : P) :
    D.Laws K a v ↔
      ∀ f x, D.compare v f (evaluate D.M (D.shiftsAfter K a v) (W.left f) x) =
        evaluate D.M (D.shiftsAfter K a v) (W.right f) x := by
  simp only [Laws, D.run_overwrite]

variable (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))

include align in
/-- Theorem 21.28. The signed equation with the effective input operator
is equivalent to all of the original laws after substitution. -/
theorem laws_iff (a : ↥K → A) (v : P) :
    D.Laws K a v ↔ D.overwriteD K a = D.overwriteBase K + D.overwriteB K v := by
  rw [D.laws_iff_evaluate]
  refine (Network.laws_iff D.M W (D.shiftsAfter K a v) (D.comparisons v) align).trans ?_
  rw [D.defect_overwrite, sub_eq_zero]

/-- Theorem 21.28. No solutions or concrete replacement values are lost,
including when the chosen set is empty. -/
def valuesEquiv (v : P) :
    {a : ↥K → A // D.Laws K a v} ≃
      {a : ↥K → A // D.overwriteD K a = D.overwriteBase K + D.overwriteB K v} where
  toFun a := ⟨a.val, (D.laws_iff K align a.val v).mp a.property⟩
  invFun a := ⟨a.val, (D.laws_iff K align a.val v).mpr a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The recovered equation values retain each written coefficient exactly. -/
theorem valuesEquiv_apply (v : P) (a : {a : ↥K → A // D.Laws K a v}) :
    (D.valuesEquiv K align v a).val = a.val := rfl

end SHIGURE.Ariadne.Network.Primitives
