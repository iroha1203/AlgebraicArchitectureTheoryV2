import Formal.SHIGURE.Part4.Ariadne.PinPointExtend

/-! # The specified repair exists in Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin
open Quiver AffineTower CategoryTheory
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)
variable {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  (L R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A) (v : Edge V → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
variable {x y : V}
variable {S : Set D.Candidate} (p : Repair (frame L R K c align) D S)

/-- The same upper lift on the old and new names realizes
the common operation because the original maps coincide. -/
def pairLift : Edge (Node D) → Vertical (linear k A ⋙ terminal k A) (point k A) :=
  duplicate D p.lift (fun e => p.lift e.val)

/-- Construct the repair directly in Definition 11.4, including
the lifts, prescribed cores and both kinds of prohibition. -/
def extend : Repair (pin D L R c align p) (layout D) (scope D S) where
  lift := pairLift D L R c align p
  op := pairOp D L R c align p
  over := by
    intro a
    obtain ⟨e, rfl⟩ := (names D).symm.surjective a
    cases e with
    | inl e => exact p.over e
    | inr e =>
      exact (p.over e.val).trans (core_copy D L R (value D L R c align p) e).symm
  factor := by
    intro a
    obtain ⟨e, rfl⟩ := (names D).symm.surjective a
    cases e with
    | inl e => exact p.factor e
    | inr e => exact p.factor e.val
  face := pair_law D L R c align p
  fixed := by
    rintro _ ⟨e, he, rfl⟩
    exact p.fixed e he
  forbidden := by
    intro e he
    rcases cases_candidate D e with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact p.forbidden a (mt (scope_shared D S a).mpr he)
    · rw [base]
      exact (copy_operation D L R c align p a).symm

/-- The operation at an old name is precisely the input operation. -/
theorem extend_old (e : Edge V) :
    (extend D L R c align p).op (old D e) = p.op e := rfl

/-- The lift at the copy is the lift of the input repair, including
when its prescribed correction happens to be zero. -/
theorem extend_lift (e : Free D) :
    (extend D L R c align p).lift (copy D e) = p.lift e.val := rfl

end SHIGURE.Ariadne.Pin
