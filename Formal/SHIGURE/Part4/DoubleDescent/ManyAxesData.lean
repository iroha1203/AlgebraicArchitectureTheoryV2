import Formal.SHIGURE.Part4.DoubleDescent.InterchangeConditions
import Mathlib.CategoryTheory.Pi.Basic

/-! # Isolating one direction of a finite descent problem in Theorem 10.6

## Implementation notes

All directions start from the same family of chart objects. Hence we
use Functor.pi' at the source of the remaining transitions, but
Functor.pi on the overlap categories, which can vary with the index.
Each pair keeps its four specified exchange isomorphisms. No strict
commutation of the pullbacks is needed.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory
universe w u v a b c d e f g h l m
variable {C : Type u} [Category.{v} C] {D : Type a} [Category.{b} D]

/-- A mixed face with the four original projections fixed. -/
structure Face (p q : C ⥤ D) {E : Type c} [Category.{d} E]
    (r s : C ⥤ E) (H : Type e) [Category.{f} H] where
  /-- First chosen projection after passing to the other overlap. -/
  p' : E ⥤ H
  /-- Second chosen projection on that overlap. -/
  q' : E ⥤ H
  /-- First remaining projection on the chosen overlap. -/
  r' : D ⥤ H
  /-- Second remaining projection on the chosen overlap. -/
  s' : D ⥤ H
  /-- Exchanges at the first remaining projection. -/
  left : Change p q p' q' r r'
  /-- Exchanges at the second remaining projection. -/
  right : Change p q p' q' s s'

namespace Face
variable {p q : C ⥤ D}

/-- The original pair of directions with its comparison maps. -/
def grid {E : Type c} [Category.{d} E] {r s : C ⥤ E}
    {H : Type e} [Category.{f} H] (B : Face p q r s H) : Grid C D E H :=
  ⟨p, q, r, s, B.p', B.q', B.r', B.s', B.left, B.right⟩

variable {I : Type w} {E : I → Type c} [∀ i, Category.{d} (E i)]
  {H : I → Type e} [∀ i, Category.{f} (H i)] {r s : ∀ i, C ⥤ E i}
  (B : ∀ i, Face p q (r i) (s i) (H i))

/-- One chosen direction against all the remaining directions. -/
def combine : Grid C D (∀ i, E i) (∀ i, H i) where
  p := p
  q := q
  r := Functor.pi' r
  s := Functor.pi' s
  p' := Functor.pi fun i => (B i).p'
  q' := Functor.pi fun i => (B i).q'
  r' := Functor.pi' fun i => (B i).r'
  s' := Functor.pi' fun i => (B i).s'
  left := ⟨NatIso.pi' fun i => (B i).left.src, NatIso.pi' fun i => (B i).left.tgt⟩
  right := ⟨NatIso.pi' fun i => (B i).right.src, NatIso.pi' fun i => (B i).right.tgt⟩

/-- Mixed compatibility against the family is exactly (10.1) against each member. -/
theorem mixed_iff {X : C} (θ : p.obj X ≅ q.obj X)
    (η : (Functor.pi' r).obj X ≅ (Functor.pi' s).obj X) :
    (combine B).Mixed θ η ↔ ∀ i, (B i).grid.Mixed θ (Pi.isoApp η i) :=
  ⟨fun h i => congrFun h i, fun h => funext h⟩

end Face
end SHIGURE.Transition
