import Formal.SHIGURE.Part4.Ariadne.SpaceGlobal
import Formal.SHIGURE.Part4.Ariadne.EffectiveCriterion
import Formal.SHIGURE.Part4.Ariadne.SharedTestEquality
import Mathlib.Data.Fintype.Prod

/-! # Direct finite enumeration of the global equations of Theorem 11.7

## Implementation notes

Use the relative spaces before imposing permissions, so the enumeration
can be reused for each scope. Supply the differential and the signed
right hand side as finite linear data. No section or choice of a cover
enters these filters.
-/

namespace SHIGURE.Ariadne.GlobalList
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Space
variable [DecidableEq k]

/-- Step 5. Require zero at every forbidden candidate in the original
edge array, using the coordinate forms of its own target kernel. -/
def permitted [Fintype L.Candidate] (S : Set L.Candidate) [DecidablePred (· ∈ S)]
    (rows : ∀ x, List (R.A x →ₗ[k] k)) (a : G1 k L.P R) : Bool :=
  decide (∀ d : L.Candidate, d ∈ S ∨
    (rows d.val.2.1).all (fun f => decide (f (a.val d.val) = 0)) = true)

/-- Theorem 11.7, step 5. Directly enumerate all global edge
corrections passing the scope and the original face equation. -/
def objects [Fintype L.Candidate] [Fintype (G1 k L.P R)] (S : Set L.Candidate)
    [DecidablePred (· ∈ S)] (rows : ∀ x, List (R.A x →ₗ[k] k))
    (ys : List (G2 k L.P R →ₗ[k] k)) (D : G1 k L.P R →ₗ[k] G2 k L.P R)
    (rhs : G2 k L.P R) : Finset (G1 k L.P R) :=
  Finset.univ.filter fun a => permitted S rows a = true ∧ Effective.equal ys (D a) rhs = true

/-- Step 5. Given two accepted corrections, keep each relative vertex
label producing the second from the first. The support of the change
will follow from the support conditions at both endpoints. -/
def arrows {P : Closed K} [Fintype (G0 k P R)] (xs : List (G1 k P R →ₗ[k] k))
    (D : G0 k P R →ₗ[k] G1 k P R) (add : G1 k P R → G1 k P R → G1 k P R)
    (a b : G1 k P R) : Finset (G0 k P R) :=
  Finset.univ.filter fun x => Effective.equal xs b (add a (D x)) = true

end SHIGURE.Ariadne.GlobalList
