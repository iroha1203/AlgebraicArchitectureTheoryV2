import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.BoundedEnumeration
import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.PolynomialNoetherian
import Mathlib.RingTheory.Ideal.Operations

/-! # Finite families of polynomial membership identities

## Implementation notes

Theorem 24.3 performs the search over an integer polynomial ring. This module
takes an arbitrary tuple of integer substitutions and a single initial code.
The universal parameters will supply these inputs. A bounded list of words can
give repeated polynomials, especially for constant operations. We remove repeats
by exact coefficient comparison before indexing the simultaneous identities.
Every output is a table of polynomial codes with no correctness fields.
-/

namespace SHIGURE.PolynomialDynamics.WordSearch

open PolyCode

variable {n m : ℕ}

/-- All words of length at most `L`, in lexicographic order with the empty word first. -/
def words (m : ℕ) : ℕ → List (List (Fin m))
  | 0 => [[]]
  | L + 1 => [] :: (List.finRange m).flatMap fun j => (words m L).map (j :: ·)

/-- The word enumeration is exact even for an empty alphabet. -/
theorem mem_words_iff {w : List (Fin m)} {L : ℕ} :
    w ∈ words m L ↔ w.length ≤ L := by
  induction L generalizing w with
  | zero => simp [words]
  | succ L ih => cases w <;> simp [words, ih]

/-- Use a single code for every polynomial, retaining the last occurrence. -/
def distinct : List (PolyCode n) → List (PolyCode n)
  | [] => []
  | p :: ps =>
    let ds := distinct ps
    if ds.any (equal p) then ds else p :: ds

/-- The executable duplicate removal is the usual duplicate removal in the polynomial ring. -/
theorem map_distinct (ps : List (PolyCode n)) :
    (distinct ps).map denote = (ps.map denote).dedup := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ht : (distinct ps).any (equal p) = true ↔ denote p ∈ ps.map denote := by
      rw [List.any_eq_true, ← List.mem_dedup, ← ih, List.mem_map]
      constructor
      · rintro ⟨x, hx, he⟩
        exact ⟨x, hx, ((equal_iff _ _).mp he).symm⟩
      · rintro ⟨x, hx, he⟩
        exact ⟨x, hx, (equal_iff _ _).mpr he.symm⟩
    rw [distinct, List.map_cons]
    by_cases h : denote p ∈ ps.map denote
    · rw [if_pos (ht.mpr h), ih, List.dedup_cons_of_mem h]
    · rw [if_neg (mt ht.mp h), List.map_cons, ih, List.dedup_cons_of_notMem h]

variable (f : Fin m → Fin n → PolyCode n) (g : PolyCode n)

/-- Each substitution is interpreted as a tuple of coordinate polynomials. -/
noncomputable def operation (j : Fin m) (i : Fin n) := denote (f j i)

/-- Pull a polynomial code back along a word, starting at its first letter. -/
def along (p : PolyCode n) : List (Fin m) → PolyCode n
  | [] => p
  | j :: w => along (substitute (f j) p) w

/-- The computed word is exactly the composition of pullbacks in Setting 24.1. -/
theorem denote_along (w : List (Fin m)) :
    denote (along f g w) = wordPull (operation f) w (denote g) := by
  induction w generalizing g with
  | nil => rfl
  | cons j w ih =>
    rw [along, ih, denote_substitute, wordPull_cons]
    rfl

/-- Theorem 24.3. Compute the finite generator set `G_L` without multiplicities. -/
def generators (L : ℕ) := distinct ((words m L).map (along f g))

/-- Tuples of coefficients use this finite indexing of the actual generators. -/
abbrev Slot (L : ℕ) := Fin (generators f g L).length

/-- The representative code indexed by a generator slot. -/
def entry (L : ℕ) (i : Slot f g L) : PolyCode n := (generators f g L).get i

/-- The corresponding element of the integer polynomial ring. -/
noncomputable def generator (L : ℕ) (i : Slot f g L) := denote (entry f g L i)

/-- Each polynomial in `G_L` has a unique slot. -/
theorem generator_injective (L : ℕ) : Function.Injective (generator f g L) := by
  have hd : ((generators f g L).map denote).Nodup := by
    rw [generators, map_distinct]
    exact List.nodup_dedup _
  intro i j hij
  exact (List.Nodup.of_map _ hd).injective_get
    (List.inj_on_of_nodup_map hd (List.get_mem _ i) (List.get_mem _ j) hij)

/-- Theorem 24.3. The finite indexing covers precisely the intended set of pullbacks. -/
theorem mem_generators_iff (L : ℕ) (p : MvPolynomial (Fin n) ℤ) :
    p ∈ Set.range (generator f g L) ↔
      ∃ w, List.length w ≤ L ∧ wordPull (operation f) w (denote g) = p := by
  have e : p ∈ Set.range (generator f g L) ↔ p ∈ (generators f g L).map denote := by
    rw [List.mem_map]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, List.get_mem _ i, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
      exact ⟨i, rfl⟩
  rw [e, generators, map_distinct, List.mem_dedup, List.map_map, List.mem_map]
  simp only [Function.comp_apply, denote_along, mem_words_iff]

/-- Theorem 24.3. Linear combinations of the enumerated generators give precisely `J_L`. -/
theorem ideal_eq_span (L : ℕ) :
    wordIdeal (operation f) (fun _ : Fin 1 => denote g) L =
      Ideal.span (Set.range (generator f g L)) := by
  rw [wordIdeal]
  congr 1
  ext p
  rw [mem_generators_iff]
  exact ⟨by rintro ⟨_, w, hw, he⟩; exact ⟨w, hw, he⟩,
    by rintro ⟨w, hw, he⟩; exact ⟨0, w, hw, he⟩⟩

/-- A row gives the coefficients of a linear combination indexed by `G_L`. -/
abbrev Row (L : ℕ) := Slot f g L → PolyCode n

/-- A full table assigns a row to every pair consisting of a letter and a generator. -/
abbrev Table (L : ℕ) := Fin m → Slot f g L → Row f g L

/-- The coefficient candidates of Theorem 24.3, nested in letter, generator and slot order. -/
def tables (h L : ℕ) : List (Table f g L) :=
  let k := (generators f g L).length
  tuples (tuples (tuples (candidates n h) k) k) m

/-- Each entry independently ranges over the prescribed polynomial list. -/
theorem mem_tables_iff {h L : ℕ} {t : Table f g L} :
    t ∈ tables f g h L ↔ ∀ j i u, t j i u ∈ candidates n h := by
  simp only [tables, mem_tuples_iff]

/-- Test one identity by comparing the coefficients of the two expanded polynomials. -/
def rowCheck (L : ℕ) (j : Fin m) (i : Slot f g L) (r : Row f g L) : Bool :=
  equal (substitute (f j) (entry f g L i)) (sum fun u => times (r u) (entry f g L u))

/-- Theorem 24.3. Check every one-step identity by exact coefficient comparison. -/
def check (L : ℕ) (t : Table f g L) : Bool :=
  (List.finRange m).all fun j => (List.finRange (generators f g L).length).all fun i =>
    rowCheck f g L j i (t j i)

/-- Theorem 24.3. Passing the finite test is equivalent to all the identities in the ring. -/
theorem check_iff (L : ℕ) (t : Table f g L) :
    check f g L t = true ↔ ∀ j i,
      pull (operation f) j (generator f g L i) =
        ∑ u, denote (t j i u) * generator f g L u := by
  simp only [check, rowCheck, List.all_eq_true, List.mem_finRange, forall_const, equal_iff,
    denote_substitute, denote_sum, denote_times]
  rfl

/-- Example 24.5 with the identity operation and residual `x`. The stage-zero
table with unit coefficient passes and the table with zero coefficient fails. -/
theorem identity_table :
    let ids := fun (_ : Fin 1) (i : Fin 1) => variableCode i
    let x := variableCode (0 : Fin 1)
    check ids x 0 (fun _ _ _ => constant 1) = true ∧
      check ids x 0 (fun _ _ _ => constant 0) = false := by
  decide


section Lexicographic

variable {α β γ : Type*}

/-- Search a cartesian power in lexicographic order without storing all its rows. -/
private def firstTuple (values : List α) :
    (k : ℕ) → ((Fin k → α) → Bool) → Option (Fin k → α)
  | 0, test => [Fin.elim0].find? test
  | k + 1, test => values.findSome? fun x =>
    (firstTuple values k (fun y => test (Fin.cons x y))).map (fun y => Fin.cons x y)

/-- Depth-first search visits exactly the order of the explicit tuple enumeration. -/
private theorem firstTuple_eq (values : List α) (k : ℕ) (test : (Fin k → α) → Bool) :
    firstTuple values k test = (tuples values k).find? test := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [firstTuple, tuples, List.find?_flatMap, List.find?_map, Function.comp_def, ih]

/-- Concatenate independently chosen entries, propagating the first failure. -/
private def gather : (k : ℕ) → (Fin k → Option α) → Option (Fin k → α)
  | 0, _ => some Fin.elim0
  | k + 1, v => (v 0).bind fun x =>
    (gather k (fun i => v i.succ)).map fun y => Fin.cons x y

/-- A common tail choice can be postponed until the head test passes. -/
private theorem findSome_head (values : List α) (p : α → Bool) (o : Option β)
    (f : α → β → γ) :
    values.findSome? (fun x => if p x then o.map (f x) else none) =
      (values.find? p).bind (fun x => o.map (f x)) := by
  cases o with
  | none => simp
  | some y =>
    induction values with
    | nil => rfl
    | cons x xs ih =>
      cases hp : p x with
      | false => simpa [hp] using ih
      | true => simp [hp]

/-- For independent coordinate tests, concatenating the first successes gives
the first successful tuple in the full lexicographic enumeration. -/
private theorem find_tuples_all (values : List α) (k : ℕ) (p : Fin k → α → Bool) :
    (tuples values k).find? (fun v => (List.finRange k).all fun i => p i (v i)) =
      gather k (fun i => values.find? (p i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tuples, List.find?_flatMap, gather]
    have he (x : α) :
        ((tuples values k).map (fun y => Fin.cons x y)).find?
          (fun v => (List.finRange (k + 1)).all fun i => p i (v i)) =
        if p 0 x then
          (gather k (fun i => values.find? (p i.succ))).map (fun y => Fin.cons x y)
        else none := by
      simp only [List.find?_map, List.finRange_succ, List.all_cons, List.all_map,
        Function.comp_def, Fin.cons_zero, Fin.cons_succ]
      cases hp : p 0 x with
      | false => simp
      | true =>
        simp only [Bool.true_and, if_true]
        rw [ih (fun i => p i.succ)]
    simp only [he]
    exact findSome_head values (p 0) _
      (fun (x : α) (y : Fin k → α) => (Fin.cons x y : Fin (k + 1) → α))

end Lexicographic

/-- Theorem 24.3. A simultaneous identity family can be found one row at a time
because the coefficient choices for distinct equations are independent. -/
def firstTable (h L : ℕ) : Option (Table f g L) :=
  let k := (generators f g L).length
  let values := candidates n h
  gather m fun j => gather k fun i => firstTuple values k (rowCheck f g L j i)

/-- Theorem 24.3. The row search returns exactly the first passing full table,
including when there is no such table. -/
theorem firstTable_eq (h L : ℕ) :
    firstTable f g h L = (tables f g h L).find? (check f g L) := by
  let k := (generators f g L).length
  let rows := tuples (candidates n h) k
  let test (j : Fin m) (v : Fin k → Row f g L) :=
    (List.finRange k).all fun i => rowCheck f g L j i (v i)
  refine Eq.trans ?_ (find_tuples_all (tuples rows k) m test).symm
  apply congrArg (gather m)
  funext j
  refine Eq.trans ?_ (find_tuples_all rows k (rowCheck f g L j)).symm
  apply congrArg (gather k)
  funext i
  exact firstTuple_eq _ _ _

/-- Theorem 24.3. All finitely many coefficients are present together at a sufficiently
large stage. The bound is used only for proving termination. -/
private theorem code_family {ι : Type*} [Fintype ι] (p : ι → MvPolynomial (Fin n) ℤ) (L : ℕ) :
    ∃ h, L ≤ h ∧ ∃ c : ι → PolyCode n,
      (∀ i, c i ∈ candidates n h) ∧ ∀ i, denote (c i) = p i := by
  let h := max L (Finset.univ.sup fun i => height (p i))
  have hx (i : ι) : ∃ t ∈ candidates n h, denote t = p i :=
    exists_candidate_of_height_le _ ((Finset.le_sup (f := fun j => height (p j))
      (Finset.mem_univ i)).trans (le_max_right _ _))
  exact ⟨h, le_max_left _ _, fun i => Classical.choose (hx i),
    fun i => (Classical.choose_spec (hx i)).1, fun i => (Classical.choose_spec (hx i)).2⟩

/-- At a stationary ideal stage, the one-step images are linear combinations of
the same finite set of generators. -/
private theorem row_exists (L : ℕ)
    (hs : wordIdeal (operation f) (fun _ : Fin 1 => denote g) L =
      wordIdeal (operation f) (fun _ : Fin 1 => denote g) (L + 1))
    (j : Fin m) (i : Slot f g L) :
    ∃ c : Slot f g L → MvPolynomial (Fin n) ℤ,
      ∑ u, c u * generator f g L u = pull (operation f) j (generator f g L i) := by
  apply Ideal.mem_span_range_iff_exists_fun.mp
  rw [← ideal_eq_span]
  have hi : generator f g L i ∈ wordIdeal (operation f) (fun _ : Fin 1 => denote g) L := by
    rw [ideal_eq_span]
    exact Ideal.subset_span (Set.mem_range_self i)
  exact hs.ge (map_wordIdeal_le_succ _ _ L j (Ideal.mem_map_of_mem _ hi))

/-- Theorem 24.3. Noetherianity provides a stage where a complete enumerated table
passes coefficient comparison. No stage or table is an input. -/
theorem exists_valid_table :
    ∃ h L, L ≤ h ∧ ∃ t ∈ tables f g h L, check f g L t = true := by
  obtain ⟨L, hL⟩ := integer_ideal_stabilizes _
    (wordIdeal_mono (operation f) (fun _ : Fin 1 => denote g))
  have hx := row_exists f g L (hL (L + 1) (Nat.le_succ L))
  let c (a : Fin m × Slot f g L × Slot f g L) :=
    Classical.choose (hx a.1 a.2.1) a.2.2
  obtain ⟨h, hl, t, ht, he⟩ := code_family c L
  refine ⟨h, L, hl, fun j i u => t (j, i, u), (mem_tables_iff _ _).mpr ?_,
    (check_iff _ _ _ _).mpr ?_⟩
  · exact fun j i u => ht (j, i, u)
  · intro j i
    rw [← Classical.choose_spec (hx j i)]
    exact Finset.sum_congr rfl fun u _ => congrArg (· * generator f g L u) (he (j, i, u)).symm

section Induction

variable (L : ℕ) (t : Table f g L)

/-- The initial coefficient row singles out the empty word by polynomial comparison. -/
def seed : Row f g L :=
  fun i => if equal (entry f g L i) g then constant 1 else []

/-- The empty-word residual occurs exactly once among the distinct generators. -/
theorem seed_eq :
    ∑ i, denote (seed f g L i) * generator f g L i = denote g := by
  obtain ⟨i, hi⟩ := (mem_generators_iff f g L (denote g)).mpr ⟨[], Nat.zero_le L, rfl⟩
  rw [Finset.sum_eq_single i]
  · have ht := (equal_iff _ _).mpr (show denote (entry f g L i) = denote g from hi)
    rw [seed, if_pos ht, denote_constant, map_one, one_mul, hi]
  · intro u _ hu
    have hne : equal (entry f g L u) g ≠ true := by
      intro he
      exact hu (generator_injective f g L (((equal_iff _ _).mp he).trans hi.symm))
    rw [seed, if_neg hne, denote_nil, zero_mul]
  · exact fun hm => (hm (Finset.mem_univ _)).elim

/-- One step of proof generation pulls back the previous coefficients and then
replaces each generator by its row in the computed table. -/
def advance (p : Row f g L) (j : Fin m) : Row f g L :=
  fun u => sum fun i => times (substitute (f j) (p i)) (t j i u)

/-- The advance operation computes the pulled-back linear combination in the ring. -/
theorem advance_eq (ht : check f g L t = true) (p : Row f g L) (j : Fin m) :
    ∑ u, denote (advance f g L t p j u) * generator f g L u =
      pull (operation f) j (∑ i, denote (p i) * generator f g L i) := by
  simp only [advance, denote_sum, denote_times, Finset.sum_mul]
  rw [Finset.sum_comm, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, (check_iff f g L t).mp ht j i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_assoc, denote_substitute]
  rfl

/-- Theorem 24.3. The finite certificate also yields executable membership
coefficients for arbitrary, unbounded words. -/
def coefficients (w : List (Fin m)) : Row f g L :=
  w.foldl (advance f g L t) (seed f g L)

/-- Theorem 24.3. Each generated proof is an identity in the integer polynomial ring. -/
theorem coefficients_eq (ht : check f g L t = true) (w : List (Fin m)) :
    ∑ i, denote (coefficients f g L t w i) * generator f g L i =
      wordPull (operation f) w (denote g) := by
  induction w using List.reverseRecOn with
  | nil => exact seed_eq f g L
  | append_singleton w j ih =>
    have e : coefficients f g L t (w ++ [j]) =
        advance f g L t (coefficients f g L t w) j := by
      rw [coefficients, List.foldl_append]
      rfl
    rw [e, advance_eq f g L t ht, ih, wordPull_append_singleton]

end Induction

end SHIGURE.PolynomialDynamics.WordSearch
