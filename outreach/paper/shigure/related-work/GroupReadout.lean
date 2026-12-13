import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Function.Basic

/-!
Theorem 8.2. Each fixed test sends all ternary states to a single additive
commutative group. For several readings this group may be a product.
-/

namespace ArchSigPaper.GroupReadout

open Finset
variable {ι H : Type*} [Fintype ι] [AddCommGroup H] (a : ι → H)

/-- One fixed additive test, evaluated on a state of all the buttons. -/
def readout (x : ι → Fin 3) : H := ∑ i, ((x i).val : ℤ) • a i

/-- The value 1 is the only normal state. -/
def fault (x : Fin 3) : ℕ := if x = 1 then 0 else 1

def decidesCount : Prop :=
  ∀ x y : ι → Fin 3, readout a x = readout a y →
    ∑ i, fault (x i) = ∑ i, fault (y i)

def decidesSites : Prop :=
  ∀ x y : ι → Fin 3, readout a x = readout a y → ∀ i, x i = 1 ↔ y i = 1

/-- Every integer relation in the difference box has only even coefficients. -/
def evenRelations : Prop :=
  ∀ b : ι → ℤ, (∀ i, -2 ≤ b i ∧ b i ≤ 2) → ∑ i, b i • a i = 0 →
    ∀ i, b i % 2 = 0

private def lhs (b : ℤ) : Fin 3 := if b = -2 then 0 else if b = 2 then 2 else 1
private def rhs (b : ℤ) : Fin 3 := if b < 0 then 2 else if b > 0 then 0 else 1

/-- Orient all odd discrepancies so that only the second state has a fault there. -/
private theorem realize (b : ℤ) (hb : -2 ≤ b ∧ b ≤ 2) :
    ((lhs b).val : ℤ) - (rhs b).val = b ∧ fault (lhs b) ≤ fault (rhs b) ∧
    (b % 2 ≠ 0 → fault (lhs b) < fault (rhs b)) := by
  have h : b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem difference (x y : ι → Fin 3) :
    readout a x - readout a y = ∑ i, (((x i).val : ℤ) - (y i).val) • a i := by
  simp only [readout, sub_zsmul]
  rw [sum_add_distrib, sum_neg_distrib, sub_eq_add_neg]

theorem evenRelations_of_count (h : decidesCount a) : evenRelations a := by
  intro b hb hz i
  have eq : readout a (lhs ∘ b) = readout a (rhs ∘ b) := by
    apply sub_eq_zero.mp
    rw [difference, ← hz]
    exact sum_congr rfl fun j _ => congrArg (fun t : ℤ => t • a j) (realize _ (hb j)).1
  by_contra hn
  exact (ne_of_lt (sum_lt_sum (fun j _ => (realize (b j) (hb j)).2.1)
    ⟨i, mem_univ i, (realize _ (hb i)).2.2 hn⟩)) (h _ _ eq)

theorem sites_of_evenRelations (h : evenRelations a) : decidesSites a := by
  intro x y he i
  have par := h (fun j => ((x j).val : ℤ) - (y j).val)
    (fun j => by dsimp; omega) ((difference a x y).symm.trans (sub_eq_zero.mpr he)) i
  have digit : ∀ u v : Fin 3, ((u.val : ℤ) - v.val) % 2 = 0 → (u = 1 ↔ v = 1) := by
    decide
  exact digit _ _ par

theorem count_of_sites (h : decidesSites a) : decidesCount a := by
  intro x y he
  exact sum_congr rfl fun i _ => by simp only [fault, h _ _ he i]

/-- The three conditions of Theorem 8.2. -/
theorem count_iff_sites : decidesCount a ↔ decidesSites a :=
  ⟨fun h => sites_of_evenRelations a (evenRelations_of_count a h), count_of_sites a⟩

theorem count_iff_evenRelations : decidesCount a ↔ evenRelations a :=
  ⟨evenRelations_of_count a, fun h => count_of_sites a (sites_of_evenRelations a h)⟩

private def half (x : Fin 3) : Fin 3 := if x = 2 then 1 else 0

/-- Halve the digit differences inside one fiber, without dividing in H. -/
private def offset (x y : ι → Fin 3) : H :=
  readout a (half ∘ x) - readout a (half ∘ y)

private theorem double_offset (h : decidesSites a) {x y : ι → Fin 3}
    (he : readout a x = readout a y) : offset a x y + offset a x y = 0 := by
  have digit : ∀ u v : Fin 3, (u = 1 ↔ v = 1) →
      ((half u).val : ℤ) - (half v).val + ((half u).val - (half v).val : ℤ) =
        (u.val : ℤ) - v.val := by decide
  calc
    _ = readout a x - readout a y := by
      unfold offset
      rw [difference, difference a x y, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by
        rw [← add_zsmul]
        exact congrArg (fun t : ℤ => t • a i) (digit _ _ (h _ _ he i))
    _ = 0 := sub_eq_zero.mpr he

/-- The chosen reference depends only on the reading. -/
noncomputable def fiberCode (h : decidesCount a) (x : ι → Fin 3) : {z : H // z + z = 0} :=
  ⟨offset a x (Function.invFun (readout a) (readout a x)),
    double_offset a ((count_iff_sites a).mp h) Function.apply_invFun_apply.symm⟩

theorem eq_of_code (h : decidesCount a) {x y : ι → Fin 3}
    (he : readout a x = readout a y) (hc : fiberCode a h x = fiberCode a h y) :
    x = y := by
  have hs := (count_iff_sites a).mp h
  have hh : readout a (half ∘ x) = readout a (half ∘ y) := by
    have e := congrArg Subtype.val hc
    simp only [fiberCode, offset, he, sub_left_inj] at e
    exact e
  have digit : ∀ u v : Fin 3, (u = 1 ↔ v = 1) → (half u = 1 ↔ half v = 1) → u = v := by
    decide
  exact funext fun i => digit _ _ (hs _ _ he i) (hs _ _ hh i)

theorem fiber_injective (h : decidesCount a) (r : H) :
    Function.Injective (fun x : {x // readout a x = r} => fiberCode a h x.val) := by
  intro x y hc
  exact Subtype.ext (eq_of_code a h (x.property.trans y.property.symm) hc)

theorem injective_of_noTwoTorsion (h : decidesCount a) (ht : ∀ z : H, z + z = 0 → z = 0) :
    Function.Injective (readout a) := by
  intro x y he
  apply eq_of_code a h he
  exact Subtype.ext ((ht _ (fiberCode a h x).property).trans (ht _ (fiberCode a h y).property).symm)

open scoped Classical in
theorem torsion_bound [Fintype H] (h : decidesCount a) :
    3 ^ Fintype.card ι ≤ Fintype.card H * Fintype.card {z : H // z + z = 0} := by
  let f := fun x => (readout a x, fiberCode a h x)
  have hf : Function.Injective f := fun _ _ e =>
    eq_of_code a h (congrArg Prod.fst e) (congrArg Prod.snd e)
  simpa [Fintype.card_fun, Fintype.card_prod] using Fintype.card_le_of_injective f hf

/-- Restrict to one state per fault pattern. -/
theorem binary_bound [Fintype H] (h : decidesCount a) : 2 ^ Fintype.card ι ≤ Fintype.card H := by
  classical
  let lift : Fin 2 → Fin 3 := fun u => if u = 1 then 1 else 0
  let f := fun x : ι → Fin 2 => readout a (lift ∘ x)
  have digit : ∀ u v : Fin 2, (lift u = 1 ↔ lift v = 1) → u = v := by decide
  have hf : Function.Injective f := by
    intro x y e
    exact funext fun i => digit _ _ ((count_iff_sites a).mp h (lift ∘ x) (lift ∘ y) e i)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

/-- A single integer reading separates all three states with unit weight. -/
theorem unit_test : decidesCount (fun _ : Fin 1 => (1 : ℤ)) := by
  intro x y he
  have e : x 0 = y 0 := by
    apply Fin.ext
    have hv : ((x 0).val : ℤ) = (y 0).val := by simpa [readout] using he
    omega
  have hxy : x = y := funext fun i => by rw [Subsingleton.elim i 0, e]
  rw [hxy]

theorem zero_test : ¬ decidesCount (fun _ : Fin 1 => (0 : ℤ)) := by
  intro h
  have e := h (fun _ => 0) (fun _ => 1) (by simp [readout])
  simp [fault] at e

example : decidesSites (fun _ : Fin 1 => (1 : ℤ)) := (count_iff_sites _).mp unit_test
example : ¬ decidesSites (fun _ : Fin 1 => (0 : ℤ)) := fun h => zero_test ((count_iff_sites _).mpr h)
example : evenRelations (fun _ : Fin 1 => (1 : ℤ)) := evenRelations_of_count _ unit_test
example : ¬ evenRelations (fun _ : Fin 1 => (0 : ℤ)) :=
  fun h => zero_test ((count_iff_evenRelations _).mpr h)

#print axioms count_iff_sites
#print axioms count_iff_evenRelations
#print axioms fiber_injective
#print axioms injective_of_noTwoTorsion
#print axioms torsion_bound
#print axioms binary_bound

end ArchSigPaper.GroupReadout
