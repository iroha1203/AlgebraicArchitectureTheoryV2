import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialGenerators

/-! # A pointed extra degeneracy on the coefficient resolution (C.1)

Subtract the name of zero before iterating the extra degeneracy. Each
face is additive, so this still satisfies the extra face relations.
Preservation of zero lets us act on finitely supported coefficients.
-/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open PolynomialResolution CategoryTheory
universe u

variable {k : Type u} [CommRing k] (B : CommAlgCat.{u} k)

/-- Faces indexed by the number of layers left, including the augmentation. -/
def drop : ∀ n : ℕ, ℕ → (stage B (n+1) →+* stage B n)
  | 0, _ => (pull B (empty 1)).toRingHom
  | n+1, i => (pull B
      (SimplexCategory.δ (⟨min i (n+1), by omega⟩ : Fin (n+2))).toOrderHom).toRingHom

/-- The extra name, corrected to carry zero to zero. -/
def point (n : ℕ) (x : stage B n) : stage B (n+1) := name B n x - name B n 0

/-- The correction is zero on zero. -/
theorem point_zero (n : ℕ) : point B n 0 = 0 := sub_self _

/-- Dropping the new layer recovers the old label. -/
theorem drop_point (n : ℕ) (x : stage B n) : drop B n 0 (point B n x) = x := by
  have e (z : stage B n) : drop B n 0 (name B n z) = z := by
    cases n with
    | zero =>
      change pull B (empty 1) _ = _
      rw [augmentation_eval, evaluate_name]
    | succ n =>
      change pull B (SimplexCategory.δ (0 : Fin (n+2))).toOrderHom _ = _
      rw [first_face]
      exact evaluate_name B (n+1) z
  rw [point, map_sub, e, e, sub_zero]

/-- Every later face commutes with the pointed extra degeneracy. -/
theorem drop_point_succ (n i : ℕ) (hi : i ≤ n) (x : stage B (n+1)) :
    drop B (n+1) (i+1) (point B (n+1) x) = point B n (drop B n i x) := by
  have e (z : stage B (n+1)) :
      drop B (n+1) (i+1) (name B (n+1) z) = name B n (drop B n i z) := by
    cases n with
    | zero =>
      have : i = 0 := by omega
      subst i
      exact second_face B z
    | succ n =>
      simp only [drop, min_eq_left hi, min_eq_left (Nat.succ_le_succ hi)]
      exact face_name B n ⟨i, by omega⟩ z
  rw [point, map_sub, e, e, map_zero, point]

/-- Prepend i + 1 extra names after removing i first faces.
The unused indices above the dimension repeat the last piece. -/
def cone : ∀ n : ℕ, ℕ → stage B n → stage B (n+1)
  | 0, _ => point B 0
  | n+1, 0 => point B (n+1)
  | n+1, i+1 => fun x => point B (n+1) (cone n i (drop B n 0 x))

/-- Each piece preserves the zero coefficient. -/
theorem cone_zero (n i : ℕ) : cone B n i 0 = 0 := by
  induction n generalizing i with
  | zero => exact point_zero B _
  | succ n ih =>
    cases i with
    | zero => exact point_zero B _
    | succ i => simp only [cone, map_zero, ih, point_zero]

end SHIGURE.Transitivity.Prism
