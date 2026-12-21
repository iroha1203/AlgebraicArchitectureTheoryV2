import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.UniversalOperations
import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.WordCertificates
import Mathlib.Data.Nat.Find

/-! # A computable uniform word bound

## Implementation notes

In Theorem 24.3 a certificate can be larger than its stabilization stage.
We therefore search by a common bound on degree, coefficient magnitude and
word length. `Nat.find` uses the decidable stage test. Its existence proof is
erased from the computation. Within each stage `findSome?` stops at the first
successful length, and `find?` takes the first coefficient table. The proof
of `first_success` compares this traversal to the full ordered list.
-/

namespace SHIGURE.PolynomialDynamics

open PolyCode

namespace WordSearch

variable {n m : ℕ} (f : Fin m → Fin n → PolyCode n) (g : PolyCode n)

/-- A proposed stage and a table of the corresponding size. -/
abbrev Trial := Σ L : ℕ, Table f g L

/-- The reference order for one finite search, with length as the outer index. -/
def traversal (h : ℕ) : List (Trial f g) :=
  (List.range (h + 1)).flatMap fun L => (tables f g h L).map (Sigma.mk L)

/-- The ordered traversal uses precisely the lengths and coefficient tables of a stage. -/
theorem mem_traversal_iff (h : ℕ) (p : Trial f g) :
    p ∈ traversal f g h ↔ p.1 ≤ h ∧ p.2 ∈ tables f g h p.1 := by
  rw [traversal, List.mem_flatMap]
  constructor
  · rintro ⟨L, hl, ht⟩
    obtain ⟨t, htable, rfl⟩ := List.mem_map.mp ht
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hl), htable⟩
  · rintro ⟨hl, ht⟩
    exact ⟨p.1, List.mem_range.mpr (Nat.lt_succ_of_le hl), List.mem_map.mpr ⟨p.2, ht, rfl⟩⟩

/-- Theorem 24.3. One executable search stage, avoiding the construction of later
tables once a successful word length has been found. -/
def stage (h : ℕ) : Option (Trial f g) :=
  (List.range (h + 1)).findSome? fun L =>
    (firstTable f g h L).map (Sigma.mk L)

/-- The executable stage returns the first passing table in the specified order. -/
theorem stage_eq_find (h : ℕ) :
    stage f g h = (traversal f g h).find? (fun p => check f g p.1 p.2) := by
  simp only [traversal, List.find?_flatMap, List.find?_map, Function.comp_def, stage, firstTable_eq]

/-- Theorem 24.3. A stage succeeds exactly when a simultaneous table is present. -/
theorem stage_isSome_iff (h : ℕ) :
    (stage f g h).isSome = true ↔ ∃ L, L ≤ h ∧ ∃ t ∈ tables f g h L, check f g L t = true := by
  simp only [stage, firstTable_eq, List.findSome?_isSome_iff, List.mem_range, Nat.lt_succ_iff,
    Option.isSome_map, List.find?_isSome]

/-- Theorem 24.3. The finite search succeeds at some stage by the ascending chain
condition on the integer polynomial ring. -/
theorem terminates : ∃ h, (stage f g h).isSome = true := by
  obtain ⟨h, hh⟩ := exists_valid_table f g
  exact ⟨h, (stage_isSome_iff f g h).mpr hh⟩

/-- The first successful common size bound. This is an executable unbounded search. -/
def firstStage : ℕ := Nat.find (terminates f g)

/-- Theorem 24.3. Extract both the word length and the finite coefficient table. -/
def result : Trial f g :=
  (stage f g (firstStage f g)).get (Nat.find_spec (terminates f g))

/-- Reading the computed output agrees with running the prescribed stage. -/
theorem stage_result : stage f g (firstStage f g) = some (result f g) :=
  Option.get_mem (Nat.find_spec (terminates f g))

/-- Theorem 24.3. Every earlier stage fails and all preceding candidates in the
successful stage fail. This makes no minimality claim for stabilization alone. -/
theorem first_success :
    (∀ h < firstStage f g, stage f g h = none) ∧
    check f g (result f g).1 (result f g).2 = true ∧
    ∃ before after, traversal f g (firstStage f g) = before ++ result f g :: after ∧
      ∀ p ∈ before, (!check f g p.1 p.2) = true := by
  have hs := stage_result f g
  rw [stage_eq_find] at hs
  exact ⟨fun _ hh => Option.not_isSome_iff_eq_none.mp (Nat.find_min (terminates f g) hh),
    List.find?_eq_some_iff_append.mp hs⟩

/-- Every entry of the returned table satisfies the two numerical constraints of
the stopping stage. -/
theorem result_bounds :
    (result f g).1 ≤ firstStage f g ∧ ∀ j i u,
      (denote ((result f g).2 j i u)).totalDegree ≤ firstStage f g ∧
        ∀ a, (MvPolynomial.coeff a (denote ((result f g).2 j i u))).natAbs ≤ firstStage f g := by
  have hs := stage_result f g
  rw [stage_eq_find] at hs
  obtain ⟨hl, ht⟩ := (mem_traversal_iff _ _ _ _).mp (List.mem_of_find?_eq_some hs)
  exact ⟨hl, fun j i u => bounds_of_mem ((mem_tables_iff _ _).mp ht j i u)⟩

/-- Theorem 24.3. The returned one-step identities hold at every letter and generator. -/
theorem result_identities (j : Fin m) (i : Slot f g (result f g).1) :
    pull (operation f) j (generator f g (result f g).1 i) =
      ∑ u, denote ((result f g).2 j i u) * generator f g (result f g).1 u :=
  (check_iff _ _ _ _).mp (first_success f g).2.1 j i

/-- Compute membership coefficients from the result for any further word. -/
def wordCoefficients (w : List (Fin m)) : Row f g (result f g).1 :=
  coefficients f g (result f g).1 (result f g).2 w

/-- Verification of the unbounded-word coefficient algorithm in the integer polynomial ring. -/
theorem wordCoefficients_eq (w : List (Fin m)) :
    ∑ i, denote (wordCoefficients f g w i) * generator f g (result f g).1 i =
      wordPull (operation f) w (denote g) :=
  coefficients_eq _ _ _ _ (first_success f g).2.1 w

/-- The algorithm's output suffices for all residuals obtained from its initial code. -/
theorem allIdeal_eq :
    allIdeal (operation f) (fun _ : Fin 1 => denote g) =
      wordIdeal (operation f) (fun _ : Fin 1 => denote g) (result f g).1 := by
  refine le_antisymm ?_ (wordIdeal_le_allIdeal _ _ _)
  rw [ideal_eq_span, allIdeal_le_iff]
  intro _ w
  exact Ideal.mem_span_range_iff_exists_fun.mpr
    ⟨fun i => denote (wordCoefficients f g w i), wordCoefficients_eq f g w⟩

end WordSearch

/-- Theorem 24.3. The uniform word length is computed solely from the state count,
letter count and the two degree bounds. -/
def wordBound (N m d d₀ : ℕ) : ℕ :=
  (WordSearch.result (Universal.opCode N m d d₀) (Universal.residualCode N m d d₀)).1

/-- Theorem 24.3 for the empty alphabet. With no identities to check, the
algorithm itself returns length zero at stage zero. -/
theorem wordBound_no_operations (N d d₀ : ℕ) : wordBound N 0 d d₀ = 0 := by
  let f := Universal.opCode N 0 d d₀
  let g := Universal.residualCode N 0 d d₀
  have hs : (WordSearch.stage f g 0).isSome = true := by
    apply (WordSearch.stage_isSome_iff f g 0).mpr
    exact ⟨0, le_rfl, (fun j => Fin.elim0 j),
      (WordSearch.mem_tables_iff f g).mpr (fun j => Fin.elim0 j),
      (WordSearch.check_iff f g 0 _).mpr (fun j => Fin.elim0 j)⟩
  exact Nat.eq_zero_of_le_zero ((WordSearch.result_bounds f g).1.trans
    (Nat.find_min' (WordSearch.terminates f g) hs))

namespace Universal

variable (N m d d₀ : ℕ)

/-- Index of a generator in the computed finite set `G_B`. -/
abbrev GeneratorIndex :=
  WordSearch.Slot (opCode N m d d₀) (residualCode N m d d₀) (wordBound N m d d₀)

/-- The corresponding element of the universal polynomial ring. -/
noncomputable def generator (i : GeneratorIndex N m d d₀) : Ring N m d d₀ :=
  WordSearch.generator (opCode N m d d₀) (residualCode N m d d₀) (wordBound N m d d₀) i

/-- Theorem 24.3. The returned family of generators consists precisely of the
pullbacks of the residual along words of length at most `B`. -/
theorem mem_generator_range (p : Ring N m d d₀) :
    p ∈ Set.range (generator N m d d₀) ↔ ∃ w, List.length w ≤ wordBound N m d d₀ ∧
      wordPull (operation N m d d₀) w (residual N m d d₀) = p :=
  WordSearch.mem_generators_iff (opCode N m d d₀) (residualCode N m d d₀) _ p

/-- Theorem 24.3. The finite table returned together with the word bound. -/
def proofTable : Fin m → GeneratorIndex N m d d₀ → GeneratorIndex N m d d₀ →
    PolyCode (arity N m d d₀) :=
  (WordSearch.result (opCode N m d d₀) (residualCode N m d d₀)).2

/-- Theorem 24.3. Every row is a one-step membership identity in the universal ring. -/
theorem proofTable_eq (j : Fin m) (i : GeneratorIndex N m d d₀) :
    pull (operation N m d d₀) j (generator N m d d₀ i) =
      ∑ u, denote (proofTable N m d d₀ j i u) * generator N m d d₀ u :=
  WordSearch.result_identities (opCode N m d d₀) (residualCode N m d d₀) j i

/-- The integer polynomial coefficients of the membership proof for any word. -/
def coefficients (w : List (Fin m)) : GeneratorIndex N m d d₀ → PolyCode (arity N m d d₀) :=
  WordSearch.wordCoefficients (opCode N m d d₀) (residualCode N m d d₀) w

/-- Theorem 24.3(2). The unbounded-word proof is a polynomial linear combination
over the same finite generator set at every word. -/
theorem word_identity (w : List (Fin m)) :
    wordPull (operation N m d d₀) w (residual N m d d₀) =
      ∑ i, denote (coefficients N m d d₀ w i) * generator N m d d₀ i :=
  (WordSearch.wordCoefficients_eq (opCode N m d d₀) (residualCode N m d d₀) w).symm

/-- Every universal pulled-back residual lies in the computed finite ideal. -/
theorem allIdeal_eq_ideal :
    allIdeal (operation N m d d₀) (fun _ : Fin 1 => residual N m d d₀) =
      ideal N m d d₀ (wordBound N m d d₀) :=
  WordSearch.allIdeal_eq (opCode N m d d₀) (residualCode N m d d₀)

/-- Theorem 24.3(1). The returned stage and its successor agree with all later stages. -/
theorem ideal_stabilizes (L : ℕ) (hL : wordBound N m d d₀ ≤ L) :
    ideal N m d d₀ (wordBound N m d d₀) = ideal N m d d₀ (wordBound N m d d₀ + 1) ∧
      ideal N m d d₀ (wordBound N m d d₀ + 1) = ideal N m d d₀ L := by
  have h := allIdeal_eq_ideal N m d d₀
  rw [ideal] at h
  have he := wordIdeal_eq_of_allIdeal_eq _ _ h (Nat.le_succ _)
  exact ⟨he, he.symm.trans (wordIdeal_eq_of_allIdeal_eq _ _ h hL)⟩

/-- Specialization preserves the generated identities themselves, over any commutative ring. -/
theorem specialize_word_identity {R : Type*} [CommRing R]
    (op : Fin m → Fin N → MvPolynomial (Fin N) R) (g : MvPolynomial (Fin N) R)
    (hop : ∀ j r, (op j r).totalDegree ≤ d) (hg : g.totalDegree ≤ d₀) (w : List (Fin m)) :
    wordPull op w g = ∑ i, specialize d d₀ op g (denote (coefficients N m d d₀ w i)) *
      specialize d d₀ op g (generator N m d d₀ i) := by
  have e := congrArg (specialize d d₀ op g) (word_identity N m d d₀ w)
  rw [specialize_wordPull _ _ _ _ hop, specialize_residual _ _ _ _ hg, map_sum] at e
  simpa only [map_mul] using e

end Universal

/-- Theorem 24.3(3). Specialize the single universal residual separately at each
index. Neither the word bound nor the search takes the number of residuals as input. -/
theorem allIdeal_eq_wordIdeal {N m q : ℕ} {R : Type*} [CommRing R]
    (op : Fin m → Fin N → MvPolynomial (Fin N) R) (ρ : Fin q → MvPolynomial (Fin N) R)
    {d d₀ : ℕ} (hop : ∀ j r, (op j r).totalDegree ≤ d) (hρ : ∀ i, (ρ i).totalDegree ≤ d₀) :
    allIdeal op ρ = wordIdeal op ρ (wordBound N m d d₀) := by
  refine le_antisymm ((allIdeal_le_iff _ _).mpr ?_) (wordIdeal_le_allIdeal _ _ _)
  intro i w
  have hu := (Universal.allIdeal_eq_ideal N m d d₀).le
    (mem_allIdeal (Universal.operation N m d d₀) (fun _ : Fin 1 => Universal.residual N m d d₀) 0 w)
  have hr := Universal.specialize_ideal d d₀ op ρ hop i (hρ i) (wordBound N m d d₀)
    (Ideal.mem_map_of_mem _ hu)
  rwa [Universal.specialize_wordPull _ _ _ _ hop,
    Universal.specialize_residual _ _ _ _ (hρ i)] at hr

end SHIGURE.PolynomialDynamics
