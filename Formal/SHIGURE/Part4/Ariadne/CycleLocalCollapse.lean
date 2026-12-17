import Formal.SHIGURE.Part4.Ariadne.CycleLocalRestrict
import Formal.SHIGURE.Part4.Ariadne.CycleTableCounts

/-! # Discarding the comparisons before gluing in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory
variable (T : A ≃ₗ[F] A) (S : Set design.Candidate)

/-- The induced map on local isomorphism classes. -/
def legClass (i : Bool) : Quotient (isIsomorphicSetoid (Side T S i)) →
    Quotient (isIsomorphicSetoid (Shared T)) :=
  Quotient.map (leg T S i).obj fun _ _ ⟨f⟩ => ⟨(leg T S i).mapIso f⟩

/-- The set pullback after taking local classes first. -/
abbrev Early := {p : Quotient (isIsomorphicSetoid (Side T S false)) ×
    Quotient (isIsomorphicSetoid (Side T S true)) //
    legClass T S false p.1 = legClass T S true p.2}

/-- On either edge the local classes collapse to one, even at full permission. -/
theorem side_subsingleton (i : Bool) :
    Subsingleton (Quotient (isIsomorphicSetoid (Side T S i))) := by
  constructor
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  exact Quotient.sound ⟨asIso ((sideHom T S i x y).symm 0)⟩

/-- The two reference repairs agree up to isomorphism on the overlap. -/
def earlyUnique : Unique (Early T S) where
  default := ⟨(Quotient.mk _ (origin T S false), Quotient.mk _ (origin T S true)),
    Quotient.sound ⟨asIso (freeArrow T _ _ 0)⟩⟩
  uniq _ := by
    letI := side_subsingleton T S false
    letI := side_subsingleton T S true
    exact Subsingleton.elim _ _

/-- Taking local classes loses information for both choices of transport. -/
theorem early_failure :
    Nat.card (Early shear Set.univ) = 1 ∧
    Nat.card (Components (diagram shear) design Set.univ) = 3 ∧
    Nat.card (Early straight Set.univ) = 1 ∧
    Nat.card (Components (diagram straight) design Set.univ) = 9 := by
  letI := earlyUnique shear Set.univ
  letI := earlyUnique straight Set.univ
  exact ⟨Nat.card_unique, congrArg (fun z => z.2.2.2) cycle_table.2.1,
    Nat.card_unique, congrArg (fun z => z.2.2.2) cycle_table.2.2⟩

end SHIGURE.Ariadne.RoundTrip
