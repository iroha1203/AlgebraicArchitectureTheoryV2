import Formal.SHIGURE.Part4.Ariadne.ExposeCandidate
import Formal.SHIGURE.Part4.Ariadne.ExposeForward

/-! # Using the primitive comparison in strict composition in Theorem 11.9

## Implementation notes

Take the full repair groupoid first, then impose the permission
tests in the strict pair. The second input reads the same abstract
candidate names under the edge bijection. Both shared projections
are computed directly from the respective repair and its labels.
-/

noncomputable section
namespace SHIGURE.Ariadne.Expose
open Rename Relabel
open CategoryTheory
universe u v w t i j m n r s u' v' r' s' l o h z
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
  {C : Comparison H H'} {L : Layout K} {M : Layout K'}
variable {U : Type l} {N : Type o} (a : U → Edge V) (b : N → V)
variable (D : Marking C L M)

/-- The return comparison preserves the same projection to shared
objects and arrows at every permission set. -/
theorem backward_shared (S : Set L.Candidate) :
    backward D S ⋙ read a b H L S = renamed a b C M (scope D S) :=
  inverse_shared _ _ (backward_forward D S) (shared a b D S)

/-- Theorem 11.9. Replace the internal presentation in a strict
composition for every external groupoid over the shared tuples
and every pair of independently chosen permission sets. -/
def replace {J : Type h} [Groupoid.{z} J]
    {E' : Type*} {A : E' → Type*} [∀ d, Zero (A d)]
    (γ : J ⥤ Reading (∀ u, R.A (a u).2.1) (∀ n, Vertical p (X (b n))))
    (v : ∀ d, J → A d) (S : Set L.Candidate) (P : Set E') :
    StrictPair.Pair (read a b H L Set.univ) γ
        (StrictPair.allowed (value H L Set.univ) S) (StrictPair.allowed v P) ≌
      StrictPair.Pair (renamed a b C M (scope D Set.univ)) γ
        (StrictPair.allowed (imageValue D Set.univ) S) (StrictPair.allowed v P) :=
  external _ _ (forward_backward D Set.univ) (backward_forward D Set.univ)
    (shared a b D Set.univ) _ _ (forward_value D Set.univ) γ v S P

end SHIGURE.Ariadne.Expose
