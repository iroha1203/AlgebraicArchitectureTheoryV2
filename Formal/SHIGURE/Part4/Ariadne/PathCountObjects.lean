import Formal.SHIGURE.Part4.Ariadne.PathScopePairs
import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting actual repairs on the path of Example 11.15

## Implementation notes

Projecting to the permitted coordinates gives explicit inverses by filling
forbidden shifts with zero. Counting all pairs without these conditions
would count repairs outside the chosen scope.
-/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep

/-- With neither edge permitted, both shifts must vanish. -/
def nonePairs : Pairs ∅ ≃ Unit where
  toFun _ := ()
  invFun _ := basePair
  left_inv a := Subtype.ext (Prod.ext
    (a.property.1 (by simp)).symm (a.property.2 (by simp)).symm)
  right_inv _ := Subsingleton.elim _ _

/-- Permission for the first edge leaves its shift as the only parameter. -/
def leftPairs : Pairs {left} ≃ F where
  toFun a := a.val.1
  invFun u := ⟨(u, 0), fun h => (h rfl).elim, fun _ => rfl⟩
  left_inv a := Subtype.ext (Prod.ext rfl (a.property.2 distinct.symm).symm)
  right_inv _ := rfl

/-- Permission for the second edge leaves its shift as the only parameter. -/
def rightPairs : Pairs {right} ≃ F where
  toFun a := a.val.2
  invFun v := ⟨(0, v), fun _ => rfl, fun h => (h rfl).elim⟩
  left_inv a := Subtype.ext (Prod.ext (a.property.1 distinct).symm rfl)
  right_inv _ := rfl

/-- With both edges permitted and no faces, the two shifts vary independently. -/
def allPairs : Pairs Set.univ ≃ F × F where
  toFun a := a.val
  invFun z := ⟨z, fun h => (h trivial).elim, fun h => (h trivial).elim⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The object column of Example 11.15 counts affine repairs before reidentification. -/
theorem object_counts :
    Nat.card (Repairs ∅) = 1 ∧ Nat.card (Repairs {left}) = 3 ∧
    Nat.card (Repairs {right}) = 3 ∧ Nat.card (Repairs Set.univ) = 9 := by
  have hF : Nat.card F = 3 := Nat.card_zmod 3
  exact ⟨(Nat.card_congr ((pairs ∅).trans nonePairs)).trans Nat.card_unique,
    (Nat.card_congr ((pairs {left}).trans leftPairs)).trans hF,
    (Nat.card_congr ((pairs {right}).trans rightPairs)).trans hF,
    (Nat.card_congr ((pairs Set.univ).trans allPairs)).trans
      ((Nat.card_prod F F).trans (congrArg (fun n : Nat => n * n) hF))⟩

end SHIGURE.Ariadne.TwoStep
