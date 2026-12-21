import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.PolynomialCodes
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

/-! # Enumerating bounded integer polynomials

## Implementation notes

Theorem 24.3 asks for simultaneous bounds on total degree and on the absolute
values of coefficients. Generating unrestricted term lists of bounded length
would give neither condition. We enumerate all admissible exponent vectors first,
then assign one integer to each vector. Using list order fixes a lexicographic
traversal for the search, including the unique empty tuple in dimension zero.
-/

namespace SHIGURE.PolynomialDynamics

/-- Theorem 24.3. Ordered cartesian powers, with the first coordinate outermost. -/
def tuples {α : Type*} (values : List α) : (n : ℕ) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n + 1 => values.flatMap fun x =>
    (tuples values n).map fun y => Fin.cons x y

/-- A tuple occurs exactly when every coordinate occurs in the supplied alphabet. -/
theorem mem_tuples_iff {α : Type*} {values : List α} {n : ℕ} {f : Fin n → α} :
    f ∈ tuples values n ↔ ∀ i, f i ∈ values := by
  induction n with
  | zero =>
    have h : f = Fin.elim0 := funext fun i => Fin.elim0 i
    exact ⟨fun _ i => Fin.elim0 i, fun _ => List.mem_singleton.mpr h⟩
  | succ n ih =>
    rw [tuples, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hy⟩
      obtain ⟨y, hty, rfl⟩ := List.mem_map.mp hy
      intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hx
      | succ i => simpa only [Fin.cons_succ] using ih.mp hty i
    · intro h
      exact ⟨f 0, h 0, List.mem_map.mpr
        ⟨Fin.tail f, ih.mpr (fun i => h i.succ), Fin.cons_self_tail f⟩⟩

namespace PolyCode

open MvPolynomial

variable {n d h : ℕ}

/-- The exponent vectors of total degree at most `d`, in fixed coordinate order. -/
def indices (n d : ℕ) : List (Fin n → ℕ) :=
  ((tuples (List.range (d + 1)) n).filter fun a => decide ((List.ofFn a).sum ≤ d)).dedup

/-- The coordinate box covers every vector passing the total degree test. -/
theorem mem_indices_iff (a : Fin n → ℕ) :
    a ∈ indices n d ↔ (∑ i, a i) ≤ d := by
  rw [indices, List.mem_dedup, List.mem_filter, decide_eq_true_eq, Fin.sum_ofFn]
  refine ⟨And.right, fun h => ⟨mem_tuples_iff.mpr ?_, h⟩⟩
  intro i
  have hi : a i ≤ ∑ j, a j :=
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact List.mem_range.mpr (Nat.lt_succ_of_le (hi.trans h))

/-- One finite index for each monomial in the degree bound. -/
abbrev Index (n d : ℕ) := Fin (indices n d).length

/-- The ordinary exponent vector carried by a finite monomial index. -/
def vector (i : Index n d) : Fin n → ℕ := (indices n d).get i

/-- The monomial index regarded in the polynomial ring of mathlib. -/
noncomputable def multi (i : Index n d) : Fin n →₀ ℕ := exponent (vector i)

/-- Distinct indices remain distinct after conversion to finitely supported vectors. -/
theorem multi_injective : Function.Injective (multi (n := n) (d := d)) := by
  intro i j h
  have e : vector i = vector j := Finsupp.equivFunOnFinite.symm.injective h
  exact (List.nodup_dedup _).get_inj_iff.mp e

/-- Theorem 24.3. The indexing of coefficient variables covers just the required powers. -/
theorem exists_multi_iff (a : Fin n →₀ ℕ) :
    (∃ i : Index n d, multi i = a) ↔ a.sum (fun _ e => e) ≤ d := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← mem_indices_iff, List.mem_iff_get]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (congrArg exponent hi).trans (exponent_coe a)⟩

section Expansion

variable {R : Type*} [CommRing R]

/-- Each coefficient of a bounded expansion is read at its unique coordinate. -/
theorem coeff_expansion (c : Index n d → R) (i : Index n d) :
    coeff (multi i) (∑ j, monomial (multi j) (c j)) = c i := by
  rw [coeff_sum]
  simp [coeff_monomial, multi_injective.eq_iff]

/-- Coefficients at powers outside the indexing set vanish. -/
theorem coeff_expansion_outside (c : Index n d → R) (a : Fin n →₀ ℕ)
    (ha : ¬∃ i : Index n d, multi i = a) :
    coeff a (∑ j, monomial (multi j) (c j)) = 0 := by
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [coeff_monomial, if_neg (fun e => ha ⟨i, e⟩)]

/-- Theorem 24.3. Every bounded polynomial over an arbitrary ring is recovered by
specializing one coefficient for each index, including zero coefficients. -/
theorem expansion_eq (p : MvPolynomial (Fin n) R) (hp : p.totalDegree ≤ d) :
    (∑ i : Index n d, monomial (multi i) (coeff (multi i) p)) = p := by
  apply MvPolynomial.ext
  intro a
  by_cases ha : ∃ i : Index n d, multi i = a
  · obtain ⟨i, rfl⟩ := ha
    exact coeff_expansion (fun j => coeff (multi j) p) i
  · rw [coeff_expansion_outside _ a ha]
    by_contra hc
    exact ha ((exists_multi_iff _).mpr
      ((le_totalDegree (mem_support_iff.mpr (Ne.symm hc))).trans hp))

end Expansion

/-- The signed coefficient alphabet, from `-h` through `h`. -/
def integers (h : ℕ) : List ℤ := (List.range (2 * h + 1)).map fun z : ℕ => (z : ℤ) - h

/-- Signed enumeration has exactly the absolute value constraint from Theorem 24.3. -/
theorem mem_integers_iff (z : ℤ) : z ∈ integers h ↔ z.natAbs ≤ h := by
  rw [integers, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hle := List.mem_range.mp hi
    omega
  · intro hz
    exact ⟨(z + h).toNat, List.mem_range.mpr (by omega), by omega⟩

/-- A complete table of signed coefficients as an executable polynomial. -/
def table (c : Index n d → ℤ) : PolyCode n :=
  sum fun i => [(vector i, c i)]

/-- Reading a table is the canonical monomial sum in the integer polynomial ring. -/
theorem denote_table (c : Index n d → ℤ) :
    denote (table c) = ∑ i, monomial (multi i) (c i) := by
  simp only [table, denote_sum, denote_cons, denote_nil, add_zero, multi]

/-- Theorem 24.3. The candidates for one coefficient of a membership identity. -/
def candidates (n h : ℕ) : List (PolyCode n) :=
  (tuples (integers h) (indices n h).length).map (fun c => table (n := n) (d := h) c)

/-- Every code at stage `h` respects both bounds, including after interpreting the code. -/
theorem bounds_of_mem {t : PolyCode n} (ht : t ∈ candidates n h) :
    (denote t).totalDegree ≤ h ∧ ∀ a, (coeff a (denote t)).natAbs ≤ h := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
  rw [denote_table]
  constructor
  · apply Finset.sup_le
    intro a ha
    by_contra hdeg
    exact mem_support_iff.mp ha
      (coeff_expansion_outside c a (mt (exists_multi_iff _).mp hdeg))
  · intro a
    by_cases ha : ∃ i : Index n h, multi i = a
    · obtain ⟨i, rfl⟩ := ha
      rw [coeff_expansion]
      exact (mem_integers_iff _).mp (mem_tuples_iff.mp hc i)
    · rw [coeff_expansion_outside _ a ha]
      exact Nat.zero_le _

/-- Theorem 24.3. Every integer polynomial respecting both bounds occurs at the stage. -/
theorem exists_candidate_iff (p : MvPolynomial (Fin n) ℤ) :
    (∃ t ∈ candidates n h, denote t = p) ↔
      p.totalDegree ≤ h ∧ ∀ a, (coeff a p).natAbs ≤ h := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact bounds_of_mem ht
  · rintro ⟨hd, hc⟩
    let c : Index n h → ℤ := fun i => coeff (multi i) p
    have hmem : c ∈ tuples (integers h) (indices n h).length :=
      mem_tuples_iff.mpr fun i => (mem_integers_iff _).mpr (hc _)
    exact ⟨table c, List.mem_map.mpr ⟨c, hmem, rfl⟩, (denote_table c).trans (expansion_eq p hd)⟩

/-- An existence bound for the termination argument. It is used only in proofs. -/
noncomputable def height (p : MvPolynomial (Fin n) ℤ) : ℕ :=
  max p.totalDegree (p.support.sup fun a => (coeff a p).natAbs)

/-- Every stage from `height` onward contains a code for the given polynomial. -/
theorem exists_candidate_of_height_le (p : MvPolynomial (Fin n) ℤ) (hp : height p ≤ h) :
    ∃ t ∈ candidates n h, denote t = p := by
  rw [height, max_le_iff] at hp
  refine (exists_candidate_iff p).mpr ⟨hp.1, fun a => ?_⟩
  by_cases ha : coeff a p = 0
  · rw [ha]
    exact Nat.zero_le _
  · exact (Finset.le_sup (f := fun b => (coeff b p).natAbs)
      (mem_support_iff.mpr ha)).trans hp.2

end PolyCode

end SHIGURE.PolynomialDynamics
