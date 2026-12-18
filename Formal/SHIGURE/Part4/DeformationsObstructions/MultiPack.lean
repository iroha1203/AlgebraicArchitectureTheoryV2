import Formal.SHIGURE.Part4.DeformationsObstructions.MultiData

/-! # Square-free coefficients in Setting 12.15 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open TrivSqZeroExt
open scoped DualNumber
variable {k : Type u}

/-- The coefficients in degrees zero, i, j and ij. -/
def pack₂ (a b c d : k) : Pair k := ((a,b),(c,d))

/-- The coefficients in order 0, 1, 2, 3, 12, 13, 23 and 123. -/
def pack₃ (a b c d e f g h : k) : Triple k := (pack₂ a b c e,pack₂ d f g h)

/-- No additional terms occur in the pair ring. -/
theorem pair_cases (x : Pair k) : ∃ a b c d, x = pack₂ a b c d := by
  rcases x with ⟨⟨a,b⟩,c,d⟩
  exact ⟨a,b,c,d,rfl⟩

/-- No additional terms occur in the triple ring. -/
theorem triple_cases (x : Triple k) : ∃ a b c d e f g h, x = pack₃ a b c d e f g h := by
  rcases x with ⟨y,z⟩
  obtain ⟨a,b,c,e,rfl⟩ := pair_cases y
  obtain ⟨d,f,g,h,rfl⟩ := pair_cases z
  exact ⟨a,b,c,d,e,f,g,h,rfl⟩

/-- Equality of all four coefficients detects equality. -/
theorem pack₂_eq {a b c d i j l m : k} :
    pack₂ a b c d = pack₂ i j l m ↔ a = i ∧ b = j ∧ c = l ∧ d = m := by
  change ((a,b),(c,d)) = ((i,j),(l,m)) ↔ _
  simp only [Prod.mk.injEq,and_assoc]

/-- Equality of all eight coefficients detects equality. -/
theorem pack₃_eq {a b c d e f g h i j l m n p q r : k} :
    pack₃ a b c d e f g h = pack₃ i j l m n p q r ↔
    a = i ∧ b = j ∧ c = l ∧ d = m ∧ e = n ∧ f = p ∧ g = q ∧ h = r := by
  change (pack₂ a b c e,pack₂ d f g h) = (pack₂ i j l n,pack₂ m p q r) ↔ _
  simp only [Prod.mk.injEq,pack₂_eq,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_left_comm

end SHIGURE.Mixed
