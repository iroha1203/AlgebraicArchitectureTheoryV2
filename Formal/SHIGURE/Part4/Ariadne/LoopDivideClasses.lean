import Formal.SHIGURE.Part4.Ariadne.LoopDivideData
import Formal.SHIGURE.Part4.Ariadne.LoopInputClasses

/-! # The free new vertex in Example 11.17

## Implementation notes

The first correction can be chosen independently for every original repair.
For the inverse on isomorphism classes we choose correction zero in each
fiber of contraction. This avoids choosing a repair in the empty row.
-/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open Subdivision CategoryTheory

variable (S : Set design.Candidate)

/-- Example 11.17. An automorphism of a lift is determined by its
contraction, which fixes the original vertex. -/
def expandedUniqueAut (A : Expanded S) : Unique (Aut A) where
  default := 1
  uniq _ := Aut.ext ((contractHom S A A).injective
    ((hom_subsingleton S _ _).allEq _ _))

/-- Example 11.17. A reidentification between two lifts exists exactly
when their original repairs agree, independently of the first corrections. -/
theorem expanded_iso_iff (A B : Expanded S) :
    IsIsomorphic A B ↔ (contract S A).1 = (contract S B).1 :=
  Groupoid.isIsomorphic_iff_nonempty_hom.trans
    ((contractHom S A B).nonempty_congr.trans (nonempty_hom_iff_eq S _ _))

/-- Example 11.17. With the new vertex free, every class contains
the lift of its contraction with first correction zero. -/
def expandedComponentsEquiv :
    Components (division.frame diagram) (layout repeated design)
      (scope repeated design eligible S) ≃ Repairs S where
  toFun := Quotient.lift (fun A => (contract S A).1)
    (fun A B h => (expanded_iso_iff S A B).mp h)
  invFun q := ((contract S).symm (q, 0)).component
  left_inv q := Quotient.inductionOn q fun A =>
    Quotient.sound ((expanded_iso_iff S
      ((contract S).symm ((contract S A).1, 0)) A).mpr
        (by rw [Equiv.apply_symm_apply]))
  right_inv q := congrArg Prod.fst ((contract S).apply_symm_apply (q, 0))

/-- Example 11.17. Forbidding the candidate still precludes any repair.
Permitting it gives three lifts for each of the three original repairs. -/
theorem expanded_counts :
    Nat.card (Expanded ∅) = 0 ∧ Nat.card (Expanded Set.univ) = 9 := by
  constructor
  · letI : IsEmpty (Expanded ∅) := ⟨fun A => (required ∅ (contract ∅ A).1).elim⟩
    exact Nat.card_of_isEmpty
  · have h : Nat.card F = 3 := Nat.card_zmod 3
    rw [Nat.card_congr (contract Set.univ), Nat.card_prod, object_counts.2, h]

/-- Example 11.17. Taking classes removes the free choice of the
first correction from the object count in the middle column. -/
theorem expanded_class_counts :
    Nat.card (Components (division.frame diagram) (layout repeated design)
      (scope repeated design eligible ∅)) = 0 ∧
    Nat.card (Components (division.frame diagram) (layout repeated design)
      (scope repeated design eligible Set.univ)) = 3 := by
  rw [Nat.card_congr (expandedComponentsEquiv ∅), Nat.card_congr (expandedComponentsEquiv Set.univ)]
  exact object_counts

end SHIGURE.Ariadne.DoubleLoop
