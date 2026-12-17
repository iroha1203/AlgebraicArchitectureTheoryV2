import Formal.SHIGURE.Part4.Ariadne.NetworkSplitClasses

/-! # The four permission columns after subdivision in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open Subdivision

variable (x y : F)

/-- Count the lifts of repairs for the four original permission sets. -/
def expandedCounts := columns fun S => Nat.card (Expanded x y S)

/-- Count the actual isomorphism classes with the new vertex free. -/
def expandedClasses := columns fun S =>
  Nat.card (Components ((division x y).frame (diagram true x y)) (layout repeated design)
    (scope repeated design eligible S))

/-- The product description ensures that zero counts mean empty columns. -/
theorem finite_expanded (S : Set design.Candidate) : Finite (Expanded x y S) := by
  letI := finite_repairs true x y S
  exact Finite.of_injective _ (contract x y S).injective

/-- The three first corrections triple the object count in every scope. -/
theorem expanded_card (S : Set design.Candidate) :
    Nat.card (Expanded x y S) = Nat.card (Repairs true x y S) * 3 := by
  have h : Nat.card F = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.card_congr (contract x y S), Nat.card_prod, h]

/-- Passing to isomorphism classes removes the extra factor in each
column, including the empty column for inconsistent inputs. -/
theorem expanded_class_table : expandedClasses x y = classes true x y := by
  rw [class_table]
  exact congrArg columns (funext fun S => Nat.card_congr (expandedComponentsEquiv x y S))

/-- For all nine inputs only the first column depends on agreement. -/
theorem expanded_counts :
    expandedCounts x y = ((if y - x = 0 then 9 else 0), 9, 9, 27) := by
  have h := original_counts x y
  simp only [counts, columns, Prod.mk.injEq] at h
  simp only [expandedCounts, columns, expanded_card, h.1, h.2.1, h.2.2.1, h.2.2.2]
  split <;> rfl

end SHIGURE.Ariadne.Network
