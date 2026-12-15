import Formal.SHIGURE.Part4.HomologicalFoundations.PrismCone

/-! # Intersections of the pieces of the pointed prism (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open PolynomialResolution CategoryTheory
universe u

variable {k : Type u} [CommRing k] (B : CommAlgCat.{u} k)

/-- Move an initial face past a later one. -/
theorem drop_first (n j : ℕ) (hj : j ≤ n+1) (x : stage B (n+3)) :
    drop B (n+1) 0 (drop B (n+2) (j+1) x) =
      drop B (n+1) j (drop B (n+2) 0 x) := by
  simp only [drop, min_eq_left hj, min_eq_left (Nat.succ_le_succ hj), Nat.zero_min]
  exact ConcreteCategory.congr_hom ((polynomial B).δ_comp_δ
    (i := (0 : Fin (n+2))) (j := ⟨j, by omega⟩) (Fin.zero_le _)) x

/-- Recursive description of the pieces of positive index. -/
theorem cone_next (n i : ℕ) (x : stage B (n+1)) :
    cone B (n+1) (i+1) x = point B (n+1) (cone B n i (drop B n 0 x)) := rfl

/-- The first piece is the pointed extra degeneracy. -/
theorem cone_first (n : ℕ) (x : stage B n) : cone B n 0 x = point B n x := by
  cases n <;> rfl

/-- Adjacent pieces of the pointed prism coincide at the shared face. -/
theorem cone_inner (n i : ℕ) (hi : i < n) (x : stage B (n+1)) :
    drop B (n+1) (i+1) (cone B (n+1) i x) =
      drop B (n+1) (i+1) (cone B (n+1) (i+1) x) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [cone_next B (n+1) i, drop_point_succ B (n+1) i hi.le]
    cases i with
    | zero => rw [cone_first, drop_point_succ B _ 0 (by omega), cone_first, drop_point]
    | succ i =>
      rw [cone_next, drop_point_succ B _ (i+1) hi.le, ih i (by omega)]

/-- Exterior faces before the repeated vertex. -/
theorem cone_low (n i j : ℕ) (hji : j ≤ i) (hi : i ≤ n) (x : stage B (n+2)) :
    drop B (n+2) j (cone B (n+2) (i+1) x) = cone B (n+1) i (drop B (n+1) j x) := by
  induction n generalizing i j with
  | zero =>
    have : j = 0 := by omega
    subst j
    rw [cone_next, drop_point]
  | succ n ih =>
    rw [cone_next]
    cases j with
    | zero => rw [drop_point]
    | succ j =>
      cases i with
      | zero => omega
      | succ i =>
        rw [drop_point_succ B _ _ (by omega), ih i j (by omega) (by omega),
          cone_next B (n+1) i, drop_first B _ _ (by omega)]

/-- Exterior faces after the repeated vertex. -/
theorem cone_high (n i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) (x : stage B (n+2)) :
    drop B (n+2) (j+2) (cone B (n+2) i x) = cone B (n+1) i (drop B (n+1) (j+1) x) := by
  induction n generalizing i j with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [cone_first, cone_first, drop_point_succ B _ (j+1) (by omega)]
  | succ n ih =>
    cases i with
    | zero => rw [cone_first, cone_first, drop_point_succ B _ (j+1) (by omega)]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [cone_next, drop_point_succ B _ (j+2) (by omega), ih i j (by omega) (by omega),
          cone_next B (n+1) i, drop_first B _ _ (by omega)]

end SHIGURE.Transitivity.Prism
