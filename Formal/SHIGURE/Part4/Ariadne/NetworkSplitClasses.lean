import Formal.SHIGURE.Part4.Ariadne.NetworkSplitData

/-! # Isomorphism classes after splitting the reflection in Example 11.14

## Implementation notes

Contraction forgets the first correction. Its zero value gives a section
over each old repair, so the inverse on classes works even for an empty
column. The arrow comparison identifies every other lift with this section.
-/

noncomputable section
namespace SHIGURE.Ariadne.Network
open Subdivision CategoryTheory

variable (x y : F) (S : Set design.Candidate)

/-- The new vertex can relate different lifts, but fixing a lift
leaves only the identity automorphism. -/
def expandedUniqueAut (A : Expanded x y S) : Unique (Aut A) where
  default := 1
  uniq _ := Aut.ext ((contractHom x y S A A).injective
    ((hom_subsingleton true x y S _ _).allEq _ _))

/-- The first projection of `contract` is a complete invariant
because reidentifications lift along `contractHom` in both directions. -/
theorem expanded_iso_iff (A B : Expanded x y S) :
    IsIsomorphic A B ↔ (contract x y S A).1 = (contract x y S B).1 :=
  Groupoid.isIsomorphic_iff_nonempty_hom.trans
    ((contractHom x y S A B).nonempty_congr.trans (nonempty_hom_iff_eq true x y S _ _))

/-- Each original repair gives one isomorphism class of expansions,
represented by the lift with first correction zero. -/
def expandedComponentsEquiv :
    Components ((division x y).frame (diagram true x y)) (layout repeated design)
      (scope repeated design eligible S) ≃ Repairs true x y S where
  toFun := Quotient.lift (fun A => (contract x y S A).1)
    (fun A B h => (expanded_iso_iff x y S A B).mp h)
  invFun q := ((contract x y S).symm (q, 0)).component
  left_inv q := Quotient.inductionOn q fun A =>
    Quotient.sound ((expanded_iso_iff x y S
      ((contract x y S).symm ((contract x y S A).1, 0)) A).mpr
        (by rw [Equiv.apply_symm_apply]))
  right_inv q := congrArg Prod.fst ((contract x y S).apply_symm_apply (q, 0))

end SHIGURE.Ariadne.Network
