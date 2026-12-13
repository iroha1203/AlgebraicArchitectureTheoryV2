import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-! Lemma 6.3. Uniqueness of the minimum-total weights, with arbitrary finite
index set. An ordering is constructed, rather than assumed as input. -/

namespace ArchSigPaper.UniqueWeights

open Finset
variable {ι : Type*} [Fintype ι] {b : ℕ} (a : ι → ℕ)

def value (x : ι → Fin b) : ℕ := ∑ i, a i * (x i).val

/-- Equality in the cardinality bound makes the image a full interval. -/
private theorem covers (hinj : Function.Injective (value a (b := b)))
    (heq : 1 + (b - 1) * (∑ i, a i) = b ^ Fintype.card ι)
    {t : ℕ} (ht : t < b ^ Fintype.card ι) :
    ∃ x : ι → Fin b, value a x = t := by
  classical
  have bound (x : ι → Fin b) : value a x < b ^ Fintype.card ι := by
    rw [← heq, Nat.add_comm, Nat.mul_comm, sum_mul]
    exact Nat.lt_succ_of_le (sum_le_sum fun i _ =>
      Nat.mul_le_mul_left (a i) (Nat.le_sub_one_of_lt (x i).isLt))
  let f : (ι → Fin b) → Fin (b ^ Fintype.card ι) := fun x => ⟨_, bound x⟩
  have hf : Function.Injective f := fun _ _ e => hinj (congrArg Fin.val e)
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simp⟩).2
  obtain ⟨x, hx⟩ := onto ⟨t, ht⟩
  exact ⟨x, congrArg Fin.val hx⟩

/-- The first j radix positions give exactly the usual b-ary expansion. -/
private theorem initialValue {j : ℕ} (e : Fin j → ι) (he : Function.Injective e)
    (ha : ∀ k, a (e k) = b ^ k.val)
    (x : ι → Fin b) (hx : ∀ i ∉ Set.range e, (x i).val = 0) :
    value a x = (finFunctionFinEquiv (x ∘ e)).val := by
  rw [finFunctionFinEquiv_apply]
  unfold value
  symm
  apply Fintype.sum_of_injective e he
  · intro i hi
    simp [hx i hi]
  · intro k
    simp [ha k, Nat.mul_comm]

omit [Fintype ι] in
private theorem distinct {n : ℕ} (hb : 2 ≤ b) (e : Fin n → ι)
    (ha : ∀ k, a (e k) = b ^ k.val) : Function.Injective e := by
  intro i j h
  have hij : b ^ i.val = b ^ j.val := by rw [← ha, ← ha, h]
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt | hEq | hgt
  · exact ((Nat.pow_lt_pow_right hb hlt).ne hij).elim
  · exact hEq
  · exact ((Nat.pow_lt_pow_right hb hgt).ne hij.symm).elim

/-- All positions outside the first j have weight at least b^j. -/
private theorem nextLower (hb : 2 ≤ b) (hinj : Function.Injective (value a (b := b)))
    {j : ℕ} (e : Fin j → ι) (ha : ∀ k, a (e k) = b ^ k.val) (i : ι)
    (hi : i ∉ Set.range e) : b ^ j ≤ a i := by
  classical
  have he := distinct a hb e ha
  by_contra! hlt
  let d : Fin j → Fin b := finFunctionFinEquiv.symm ⟨a i, hlt⟩
  let z : Fin b := ⟨0, by omega⟩
  let u : Fin b := ⟨1, hb⟩
  let x : ι → Fin b := fun k => if hk : k ∈ Set.range e then d hk.choose else z
  have hx : x ∘ e = d := by
    funext k
    have hk : e k ∈ Set.range e := ⟨k, rfl⟩
    simp only [Function.comp_apply, x, dif_pos hk]
    exact congrArg d (he hk.choose_spec)
  have hx0 : ∀ k ∉ Set.range e, (x k).val = 0 := fun k hk => by
    simp only [x, dif_neg hk, z]
  have hv : value a x = a i := by
    rw [initialValue a e he ha x hx0, hx]
    simp [d]
  let y : ι → Fin b := fun k => if k = i then u else z
  have hy : value a y = a i := by
    unfold value
    rw [Fintype.sum_eq_single i]
    · simp [y, u]
    · intro k hk
      simp [y, hk, z]
  have hxy := congrArg Fin.val (congrFun (hinj (hv.trans hy.symm)) i)
  rw [hx0 i hi] at hxy
  simp [y, u] at hxy

/-- At each step b^j occurs as a single weight. Smaller sums are already filled. -/
private theorem existsWeight (hb : 2 ≤ b) (hinj : Function.Injective (value a (b := b)))
    (heq : 1 + (b - 1) * (∑ i, a i) = b ^ Fintype.card ι)
    (j : ℕ) (hj : j < Fintype.card ι) : ∃ i, a i = b ^ j := by
  classical
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have prev (k : Fin j) := ih k.val k.isLt (k.isLt.trans hj)
    let e : Fin j → ι := fun k => (prev k).choose
    have ha : ∀ k, a (e k) = b ^ k.val := fun k => (prev k).choose_spec
    obtain ⟨x, hx⟩ := covers a hinj heq (Nat.pow_lt_pow_right hb hj)
    have outside : ∃ i, i ∉ Set.range e ∧ (x i).val ≠ 0 := by
      by_contra! hn
      have less : value a x < b ^ j := by
        rw [initialValue a e (distinct a hb e ha) ha x hn]
        exact (finFunctionFinEquiv (x ∘ e)).isLt
      exact less.ne hx
    obtain ⟨i, hi, hxi⟩ := outside
    refine ⟨i, le_antisymm ?_ (nextLower a hb hinj e ha i hi)⟩
    calc
      a i ≤ a i * (x i).val := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hxi)
      _ ≤ value a x := single_le_sum (f := fun k => a k * (x k).val)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      _ = b ^ j := hx

/-- Lemma 6.3. Up to reindexing the weights are exactly the powers of b. -/
theorem unique_weights (hb : 2 ≤ b) (hinj : Function.Injective (value a (b := b)))
    (heq : 1 + (b - 1) * (∑ i, a i) = b ^ Fintype.card ι) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, ∀ k, a (e k) = b ^ k.val := by
  have each (k : Fin (Fintype.card ι)) := existsWeight a hb hinj heq k.val k.isLt
  let e : Fin (Fintype.card ι) → ι := fun k => (each k).choose
  have ha : ∀ k, a (e k) = b ^ k.val := fun k => (each k).choose_spec
  have bij := (Fintype.bijective_iff_injective_and_card e).mpr ⟨distinct a hb e ha, by simp⟩
  exact ⟨Equiv.ofBijective e bij, ha⟩

#print axioms unique_weights

end ArchSigPaper.UniqueWeights
