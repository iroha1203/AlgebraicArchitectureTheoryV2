import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

/-!
Two paths in the withdrawal experiment. The weights are natural numbers and each
position has three independent switches. This file uses no assumption about the CLI.
-/
namespace ArchSigPaper
open Finset
variable {ι : Type} [Fintype ι] (a : ι → ℕ)

/-- The observed increment in one path for a vector of bounded digits. -/
def readout {k : ℕ} (x : ι → Fin k) : ℕ := ∑ i, a i * (x i).val

def detects : Prop :=
  ∀ x : ι → Fin 3, readout a x = ∑ i, a i → x = fun _ => 1

def err (x : Fin 3) : ℕ := if x = 1 then 0 else 1

def decidesCount : Prop :=
  ∀ x y : ι → Fin 3, readout a x = readout a y →
    ∑ i, err (x i) = ∑ i, err (y i)

private theorem shift {j k : ℕ} {x y : ι → Fin j} {l r : ι → Fin k}
    (h : readout a x = readout a y)
    (e : ∀ i, (l i).val + (y i).val = (r i).val + (x i).val) :
    readout a l = readout a r := by
  have he : readout a l + readout a y = readout a r + readout a x := by
    unfold readout
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← Nat.left_distrib, ← Nat.left_distrib, e i]
  rw [h] at he
  exact Nat.add_right_cancel he

private def centre (x y : Fin 2) : Fin 3 :=
  if x = y then 1 else if x = 1 then 2 else 0
private def plusBit (x : Fin 3) : Fin 2 := if x = 2 then 1 else 0
private def minusBit (x : Fin 3) : Fin 2 := if x = 0 then 1 else 0

theorem detects_iff : detects a ↔ Function.Injective (readout a (k := 2)) := by
  have unit : readout a (fun _ => (1 : Fin 3)) = ∑ i, a i := by simp [readout]
  constructor
  · intro hd x y h
    have hc : ∀ u v : Fin 2, (centre u v).val + v.val = (1 : Fin 3).val + u.val := by decide
    have e := shift a (l := fun i => centre (x i) (y i)) (r := fun _ => (1 : Fin 3))
      h (fun i => hc (x i) (y i))
    have uniq : ∀ u v : Fin 2, centre u v = 1 → u = v := by decide
    exact funext fun i => uniq _ _ (congrFun (hd _ (e.trans unit)) i)
  · intro hinj x h
    have he : ∀ u : Fin 3, (plusBit u).val + (1 : Fin 3).val = (minusBit u).val + u.val := by decide
    have e := shift a (l := fun i => plusBit (x i)) (r := fun i => minusBit (x i))
      (h.trans unit.symm) (fun i => he (x i))
    have uniq : ∀ u : Fin 3, plusBit u = minusBit u → u = 1 := by decide
    exact funext fun i => uniq _ (congrFun (hinj e) i)

/-- Realize the same difference with every unit discrepancy on the right. -/
private def left (x y : Fin 3) : Fin 3 := if x.val = y.val + 2 then 2
  else if y.val = x.val + 2 then 0 else 1
private def right (x y : Fin 3) : Fin 3 := if x = y then 1 else if x < y then 2 else 0
private def half (x : Fin 3) : Fin 3 := if x = 2 then 1 else 0

private theorem evenDiff (hd : decidesCount a) {x y : ι → Fin 3}
    (h : readout a x = readout a y) (i : ι) :
    (x i).val % 2 = (y i).val % 2 := by
  have he : ∀ u v : Fin 3, (left u v).val + v.val = (right u v).val + u.val := by decide
  have le : ∀ u v : Fin 3, err (left u v) ≤ err (right u v) := by decide
  have strict : ∀ u v : Fin 3, u.val % 2 ≠ v.val % 2 →
      err (left u v) < err (right u v) := by decide
  have e := hd _ _ (shift a (l := fun j => left (x j) (y j))
    (r := fun j => right (x j) (y j)) h fun j => he _ _)
  by_contra hn
  exact (ne_of_lt (sum_lt_sum (fun j _ => le (x j) (y j))
    ⟨i, mem_univ i, strict _ _ hn⟩)) e

theorem decidesCount_iff : decidesCount a ↔ Function.Injective (readout a (k := 3)) := by
  constructor
  · intro hd x y h
    have par := evenDiff a hd h
    have decomp (z : ι → Fin 3) :
        readout a z = 2 * readout a (fun i => half (z i)) + ∑ i, a i * ((z i).val % 2) := by
      have digit : ∀ u : Fin 3, u.val = 2 * (half u).val + u.val % 2 := by decide
      unfold readout
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.mul_left_comm, ← Nat.left_distrib]
      exact congrArg (a i * ·) (digit _)
    rw [decomp x, decomp y, show (∑ i, a i * ((x i).val % 2)) =
      ∑ i, a i * ((y i).val % 2) from sum_congr rfl fun i _ => by rw [par]] at h
    have hh := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel h)
    have uniq : ∀ u v : Fin 3, u.val % 2 = v.val % 2 →
      (half u).val % 2 = (half v).val % 2 → u = v := by decide
    exact funext fun i => uniq _ _ (par i) (evenDiff a hd hh i)
  · intro hinj x y h
    rw [hinj h]

private theorem capacity {k : ℕ} (hinj : Function.Injective (readout a (k := k))) :
    k ^ Fintype.card ι ≤ (∑ i, a i) * (k-1) + 1 := by
  classical
  have bound (x : ι → Fin k) : readout a x < (∑ i, a i) * (k-1) + 1 := by
    apply Nat.lt_succ_of_le
    rw [sum_mul]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (x i).isLt)
  let f : (ι → Fin k) → Fin ((∑ i, a i) * (k-1) + 1) := fun x => ⟨_, bound x⟩
  have hf : Function.Injective f := fun _ _ e => hinj (congrArg Fin.val e)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

theorem detection_bound (h : detects a) : 2 ^ Fintype.card ι ≤ (∑ i, a i) + 1 := by
  simpa using capacity a ((detects_iff a).mp h)

theorem count_bound (h : decidesCount a) : 3 ^ Fintype.card ι ≤ (∑ i, a i) * 2 + 1 := by
  exact capacity a ((decidesCount_iff a).mp h)

private theorem radix (n b : ℕ) :
    Function.Injective (readout (fun i : Fin n => b ^ i.val) (k := b)) := by
  intro x y e
  apply finFunctionFinEquiv.injective
  apply Fin.ext
  rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
  simpa only [readout, Nat.mul_comm] using e

theorem binary (n : ℕ) : detects (fun i : Fin n => 2 ^ i.val) ∧
    (∑ i : Fin n, 2 ^ i.val : ℕ) + 1 = 2 ^ n := by
  refine ⟨(detects_iff _).mpr (radix n 2), ?_⟩
  simpa [Finset.sum_range] using geom_sum_mul_add (1 : ℕ) n

theorem ternary (n : ℕ) : decidesCount (fun i : Fin n => 3 ^ i.val) ∧
    (∑ i : Fin n, 3 ^ i.val : ℕ) * 2 + 1 = 3 ^ n := by
  refine ⟨(decidesCount_iff _).mpr (radix n 3), ?_⟩
  simpa [Finset.sum_range] using geom_sum_mul_add (2 : ℕ) n

/-- Three independent switches, in the order C, G, V. -/
abbrev Placement := Fin 2 × Fin 2 × Fin 2
def gen (p : Placement) : Fin 3 := ⟨p.1.val + p.2.1.val, by omega⟩
def replay (p : Placement) : Fin 3 := ⟨p.1.val + p.2.2.val, by omega⟩
def bad (p : Placement) : ℕ := if gen p = 1 ∧ replay p = 1 then 0 else 1
def observe (p : ι → Placement) : ℕ × ℕ :=
  (readout a (gen ∘ p), readout a (replay ∘ p))
def sufficient {α : Type} (f : (ι → Placement) → α) : Prop :=
  ∀ p q, observe a p = observe a q → f p = f q

private def slice (x : Fin 3) : Placement :=
  if x = 0 then (0,0,1) else if x = 1 then (1,0,0) else (1,1,0)
private theorem gen_slice : ∀ x, gen (slice x) = x := by decide
private theorem replay_slice : ∀ x, replay (slice x) = 1 := by decide
private theorem bad_slice : ∀ x, bad (slice x) = err x := by decide

theorem detects_pair :
    (∀ p, observe a p = (∑ i, a i, ∑ i, a i) →
      ∀ i, gen (p i) = 1 ∧ replay (p i) = 1) ↔
      Function.Injective (readout a (k := 2)) := by
  rw [← detects_iff]
  constructor
  · intro h x hx
    have e : observe a (slice ∘ x) = (∑ i, a i, ∑ i, a i) := by
      simp [observe, Function.comp_def, gen_slice, replay_slice, readout] at hx ⊢
      exact hx
    exact funext fun i => (gen_slice _).symm.trans (h _ e i).1
  · intro h p e i
    exact ⟨congrFun (h _ (congrArg Prod.fst e)) i, congrFun (h _ (congrArg Prod.snd e)) i⟩

private theorem count_of_paths {p q : ι → Placement}
    (g : gen ∘ p = gen ∘ q) (v : replay ∘ p = replay ∘ q) :
    ∑ i, bad (p i) = ∑ i, bad (q i) := by
  refine sum_congr rfl fun i _ => ?_
  have hg : gen (p i) = gen (q i) := congrFun g i
  have hv : replay (p i) = replay (q i) := congrFun v i
  simp only [bad, hg, hv]

theorem count_pair :
    sufficient a (fun p => ∑ i, bad (p i)) ↔ Function.Injective (readout a (k := 3)) := by
  constructor
  · intro h
    apply (decidesCount_iff a).mp
    intro x y he
    have e : observe a (slice ∘ x) = observe a (slice ∘ y) := by
      simpa [observe, Function.comp_def, gen_slice, replay_slice] using he
    simpa [Function.comp_def, bad_slice] using h _ _ e
  · intro h p q e
    exact count_of_paths (h (congrArg Prod.fst e)) (h (congrArg Prod.snd e))

theorem count_iff_paths :
    sufficient a (fun p => ∑ i, bad (p i)) ↔
    sufficient a (fun p => (gen ∘ p, replay ∘ p)) := by
  constructor
  · intro h p q e
    have hi := (count_pair a).mp h
    exact Prod.ext (hi (congrArg Prod.fst e)) (hi (congrArg Prod.snd e))
  · intro h p q e
    exact count_of_paths (congrArg Prod.fst (h p q e)) (congrArg Prod.snd (h p q e))

def distance (p q : Placement) : ℕ :=
  (if p.1 = q.1 then 0 else 1) + (if p.2.1 = q.2.1 then 0 else 1) +
  (if p.2.2 = q.2.2 then 0 else 1)

def nearest (p : Placement) : Placement :=
  if distance p (1,0,0) < distance p (0,1,1) then (1,0,0) else (0,1,1)

def delta (p : Placement) : ℤ × ℤ × ℤ :=
  let q := nearest p
  ((q.1.val : ℤ) - p.1.val, (q.2.1.val : ℤ) - p.2.1.val, (q.2.2.val : ℤ) - p.2.2.val)

theorem nearest_spec : ∀ p : Placement, bad (nearest p) = 0 ∧
    distance p (nearest p) = bad p ∧
    ∀ q, bad q = 0 → q ≠ nearest p → distance p (nearest p) < distance p q := by decide

theorem delta_iff : ∀ p q, delta p = delta q ↔
    gen p = gen q ∧ replay p = replay q := by decide

theorem count_iff_edits :
    sufficient a (fun p => ∑ i, bad (p i)) ↔ sufficient a (fun p => delta ∘ p) := by
  rw [count_iff_paths]
  constructor
  · intro h p q e
    have hp := h p q e
    exact funext fun i => (delta_iff _ _).mpr
      ⟨congrFun (congrArg Prod.fst hp) i, congrFun (congrArg Prod.snd hp) i⟩
  · intro h p q e
    have he (i : ι) := (delta_iff (p i) (q i)).mp (congrFun (h p q e) i)
    exact Prod.ext (funext fun i => (he i).1) (funext fun i => (he i).2)

theorem list_nearest (p : ι → Placement) :
    (∀ i, bad ((nearest ∘ p) i) = 0) ∧
    (∑ i, distance (p i) ((nearest ∘ p) i)) = ∑ i, bad (p i) ∧
    ∀ q : ι → Placement, (∀ i, bad (q i) = 0) → q ≠ nearest ∘ p →
      (∑ i, distance (p i) ((nearest ∘ p) i)) < ∑ i, distance (p i) (q i) := by
  refine ⟨fun i => (nearest_spec _).1, sum_congr rfl fun i _ => (nearest_spec _).2.1, ?_⟩
  intro q hq ne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
  refine sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ j, (nearest_spec _).2.2 _ (hq j) hj⟩
  by_cases e : q i = nearest (p i)
  · simp [e]
  · exact le_of_lt ((nearest_spec _).2.2 _ (hq i) e)

-- A single positive amount distinguishes all three digits. Zero hides the digit.
example : detects (fun _ : Fin 1 => 1) := by
  simpa [Fin.val_eq_zero] using (binary 1).1

example : decidesCount (fun _ : Fin 1 => 1) := by
  simpa [Fin.val_eq_zero] using (ternary 1).1

example : ¬detects (fun _ : Fin 1 => 0) := by
  intro h
  have bound := detection_bound _ h
  simp at bound

example : ¬decidesCount (fun _ : Fin 1 => 0) := by
  intro h
  have bound := count_bound _ h
  simp at bound

example : sufficient (fun i : Fin 2 => 3 ^ i.val) (fun p => ∑ i, bad (p i)) :=
  (count_pair _).mpr (radix 2 3)

example : ¬sufficient (fun i : Fin 2 => 2 ^ i.val) (fun p => ∑ i, bad (p i)) := by
  intro h
  have bound := count_bound _ ((decidesCount_iff _).mpr ((count_pair _).mp h))
  simp [Fin.sum_univ_succ] at bound

#print axioms list_nearest
#print axioms nearest_spec
#print axioms delta_iff
#print axioms count_iff_edits
#print axioms detects_iff
#print axioms decidesCount_iff
#print axioms detection_bound
#print axioms count_bound
#print axioms binary
#print axioms ternary
#print axioms detects_pair
#print axioms count_pair
#print axioms count_iff_paths
end ArchSigPaper
