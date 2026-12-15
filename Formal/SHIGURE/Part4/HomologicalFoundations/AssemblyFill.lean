import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyStep

/-! # Acyclicity of the augmentation kernel by descending columns (C.1) -/

namespace SHIGURE.Transitivity.Grid
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {K : Grid R} {C : ChainComplex (ModuleCat.{u} R) ℕ}
  (a : ∀ i, K.cell i 0 →ₗ[R] C.X i)

/-- After subtracting the boundary of the correction the support is
strictly to the left of the column just treated. -/
theorem below_after_step {i j n : ℕ} (x : K.diagonal n) (e : i+j = n)
    (h : ∀ p q, i+1 ≤ p → x.val p q = 0)
    (y : K.cell i (j+1)) (hy : K.v i j y = x.val i j) :
    ∀ p q, i ≤ p → (x - K.differential n (correction e y)).val p q = 0 := by
  intro p q hp
  by_cases eq : p+q = n
  · change x.val p q - (K.differential n (correction e y)).val p q = 0
    rcases hp.eq_or_lt with rfl | hlt
    · obtain rfl : q = j := by omega
      rw [correction_at, hy, sub_self]
    · rw [h p q hlt, correction_right e y q hlt, sub_self]
  · exact (x - K.differential n (correction e y)).property p q eq

/-- Fill all kernel cycles supported in columns strictly less than b.
Each correction stays in the kernel, including at total degree zero. -/
theorem fill_columns
    (hh : ∀ i x, a i (K.h i 0 x) = (C.d (i+1) i) (a (i+1) x))
    (hb : ∀ i, Function.Exact (K.v i 0) (a i))
    (hp : ∀ i j, Function.Exact (K.v i (j+1)) (K.v i j))
    (n b : ℕ) (hle : b ≤ n+1) (x : K.diagonal n) (ha : edge a n x = 0)
    (hc : ∀ m (h : n = m+1), K.differential m (h ▸ x) = 0)
    (hs : ∀ p q, b ≤ p → x.val p q = 0) :
    ∃ y, edge a (n+1) y = 0 ∧ K.differential n y = x := by
  induction b generalizing x with
  | zero =>
    refine ⟨0, map_zero _, ?_⟩
    rw [map_zero]
    exact Subtype.ext (funext fun p => funext fun q => (hs p q (Nat.zero_le _)).symm)
  | succ i ih =>
    have e : i+(n-i) = n := by omega
    obtain ⟨y, hy⟩ := last_lift a hb hp x e ha hc (fun q => hs _ q le_rfl)
    let t := correction e y
    have ht : edge a (n+1) t = 0 := correction_edge a e y
    have hz : edge a n (x - K.differential n t) = 0 := by
      rw [map_sub, ha, ← edge_d a hh (fun i => (hb i).apply_apply_eq_zero), ht,
        map_zero, sub_self]
    have hclosed : ∀ m (h : n = m+1), K.differential m (h ▸ (x - K.differential n t)) = 0 := by
      intro m h
      subst n
      rw [map_sub, hc m rfl, differential_sq, sub_self]
    obtain ⟨z, hz', hd⟩ := ih (by omega) _ hz hclosed (below_after_step x e hs y hy)
    exact ⟨z+t, by rw [map_add, hz', ht, add_zero], by rw [map_add, hd, sub_add_cancel]⟩

end SHIGURE.Transitivity.Grid
