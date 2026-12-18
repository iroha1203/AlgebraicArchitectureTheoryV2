import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionTower

/-! # Recovering all components from a stable stage in Proposition 13.9

## Implementation notes

Use each composite of the actual transition maps above N.
The unique lifts give a direct inverse, including the case of an
empty solution set. A global surjectivity hypothesis would exclude
the nonbijective initial transition allowed in Proposition 13.9.
-/

noncomputable section
namespace SHIGURE.Determination
universe u v w t r z
open CategoryTheory Limits Opposite Solutions
namespace Stable
variable (F : ℕᵒᵖ ⥤ Type v) (N : ℕ)
  (h : ∀ n ≥ N, Function.Bijective (step F n))

/-- Restrict a solution of the tower along any comparison. -/
def restrict {i j : ℕ} (p : i ≤ j) : F.obj (op j) → F.obj (op i) :=
  F.map (homOfLE p).op

/-- Restrictions compose, including across the stabilization index. -/
theorem restrict_trans {i j k : ℕ} (p : i ≤ j) (q : j ≤ k) (x : F.obj (op k)) :
    restrict F p (restrict F q x) = restrict F (p.trans q) x := by
  unfold restrict
  rw [show (homOfLE (p.trans q)).op = (homOfLE q).op ≫ (homOfLE p).op from
    Subsingleton.elim _ _,F.map_comp]
  rfl

/-- Restriction to the same stage acts as the identity. -/
theorem restrict_self {i : ℕ} (x : F.obj (op i)) : restrict F le_rfl x = x := by
  unfold restrict
  rw [show (homOfLE (le_refl i)).op = 𝟙 (op i) from Subsingleton.elim _ _,F.map_id]
  rfl

include h in
/-- Each composite from a later stage to N is bijective. -/
theorem bijective {i : ℕ} (p : N ≤ i) : Function.Bijective (restrict F p) := by
  induction p with
  | refl =>
    rw [show restrict F (le_refl N) = id from funext (restrict_self F)]
    exact Function.bijective_id
  | @step i p ih =>
    rw [show restrict F (Nat.le_succ_of_le p) = restrict F p ∘ step F i from
      funext fun x => (restrict_trans F p (Nat.le_succ i) x).symm]
    exact ih.comp (h i p)

/-- Above N take the unique lift. Below N restrict the prescribed value. -/
def fill (x : F.obj (op N)) (i : ℕ) : F.obj (op i) :=
  if p : N ≤ i then (Equiv.ofBijective _ (bijective F N h p)).symm x
  else restrict F (Nat.le_of_not_ge p) x

/-- The lifted value always restricts to the specified solution. -/
theorem fill_above (x : F.obj (op N)) {i : ℕ} (p : N ≤ i) :
    restrict F p (fill F N h x i) = x := by
  rw [fill,dif_pos p]
  exact (Equiv.ofBijective _ (bijective F N h p)).apply_symm_apply x

/-- In particular the original value is retained. -/
theorem fill_self (x : F.obj (op N)) : fill F N h x N = x :=
  (restrict_self F _).symm.trans (fill_above F N h x le_rfl)

/-- The first part of the family consists of ordinary restrictions. -/
theorem fill_below (x : F.obj (op N)) {i : ℕ} (p : i ≤ N) :
    fill F N h x i = restrict F p x := by
  rcases p.eq_or_lt with rfl | e
  · rw [fill_self,restrict_self]
  rw [fill,dif_neg (not_le.mpr e)]

end Stable

end SHIGURE.Determination
