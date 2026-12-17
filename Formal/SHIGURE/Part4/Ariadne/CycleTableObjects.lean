import Formal.SHIGURE.Part4.Ariadne.CycleInputPairs
import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting actual repairs on the cycle of Example 11.16

## Implementation notes

Projecting to the permitted coordinates gives explicit inverses by filling
forbidden shifts with zero. Counting all pairs without these conditions
would count repairs outside the chosen scope.
-/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip

/-- Number of translations on one edge. -/
theorem plane_card : Nat.card A = 9 :=
  (Nat.card_prod F F).trans (congrArg (fun n : Nat => n * n) (Nat.card_zmod 3))

/-- With neither edge permitted, both shifts must vanish. -/
def nonePairs : Pairs ∅ ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨(0,0),fun _ => rfl, fun _ => rfl⟩
  left_inv a := Subtype.ext (Prod.ext
    (a.property.1 (by simp)).symm (a.property.2 (by simp)).symm)
  right_inv _ := Subsingleton.elim _ _

/-- Permission for the first edge leaves its shift as the only parameter. -/
def leftPairs : Pairs {left} ≃ A where
  toFun a := a.val.1
  invFun u := ⟨(u, 0), fun h => (h rfl).elim, fun _ => rfl⟩
  left_inv a := Subtype.ext (Prod.ext rfl (a.property.2 distinct.symm).symm)
  right_inv _ := rfl

/-- Permission for the second edge leaves its shift as the only parameter. -/
def rightPairs : Pairs {right} ≃ A where
  toFun a := a.val.2
  invFun v := ⟨(0, v), fun _ => rfl, fun h => (h rfl).elim⟩
  left_inv a := Subtype.ext (Prod.ext (a.property.1 distinct).symm rfl)
  right_inv _ := rfl

/-- With both edges permitted and no faces, the two shifts vary independently. -/
def allPairs : Pairs Set.univ ≃ A × A where
  toFun a := a.val
  invFun z := ⟨z, fun h => (h trivial).elim, fun h => (h trivial).elim⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The object column of Example 11.16 counts affine repairs before reidentification. -/
theorem object_counts (T : A ≃ₗ[F] A) :
    Nat.card (Repairs T ∅) = 1 ∧ Nat.card (Repairs T {left}) = 9 ∧
    Nat.card (Repairs T {right}) = 9 ∧ Nat.card (Repairs T Set.univ) = 81 := by
  exact ⟨(Nat.card_congr ((pairs T ∅).trans nonePairs)).trans Nat.card_unique,
    (Nat.card_congr ((pairs T {left}).trans leftPairs)).trans plane_card,
    (Nat.card_congr ((pairs T {right}).trans rightPairs)).trans plane_card,
    (Nat.card_congr ((pairs T Set.univ).trans allPairs)).trans
      ((Nat.card_prod A A).trans (congrArg (fun n : Nat => n * n) plane_card))⟩

end SHIGURE.Ariadne.RoundTrip
