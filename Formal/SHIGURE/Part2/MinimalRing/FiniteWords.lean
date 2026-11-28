import Formal.SHIGURE.Part2.Minimal.FiniteWords
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Finite coordinates for input and observation words

These API lemmas implement the finite free word modules in Setting 23.7
and Theorem 6.12 of the current mathematical text.
The word types are the actual typed paths used by `MinimalRing.Systems`.

## Implementation notes

Coordinates retain both a bounded typed word and a standard input/output
basis index. Finitely supported coordinates provide actual free modules,
and `Finsupp.lmapDomain` supplies the short-word inclusion and named-word
extension used in Grassmann charts. No Law quotient is taken on words.
Finiteness of sorts and operation names is precisely the hypothesis in
Setting 23.7; no nonzero coefficient-ring assumption is needed.
-/

namespace SHIGURE.MinimalRing

open SHIGURE.Minimal

noncomputable section

variable {S : Type*} {Op : S → S → Type*}

/-- Bounded input words form a finite type under the hypotheses of Setting 23.7. -/
theorem finite_shortInputWord [Finite S] [∀ s t, Finite (Op s t)] (s : S) (n : ℕ) :
    Finite (ShortInputWord Op s n) := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  letI : ∀ t : S, Finite {w : Word Op t s // w.length ≤ n} :=
    fun t => finite_bounded_words n t s
  letI : ∀ t : S, Fintype {w : Word Op t s // w.length ≤ n} :=
    fun t => Fintype.ofFinite _
  let f : (Σ t : S, {w : Word Op t s // w.length ≤ n}) → ShortInputWord Op s n :=
    fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
  refine Finite.of_surjective f ?_
  rintro ⟨⟨t, w⟩, hw⟩
  exact ⟨⟨t, ⟨w, hw⟩⟩, rfl⟩

/-- Instance form of the finite bounded-input-word theorem. -/
instance shortInputWordFinite [Finite S] [∀ s t, Finite (Op s t)] (s : S) (n : ℕ) :
    Finite (ShortInputWord Op s n) := finite_shortInputWord s n

/-- Instance form of the existing finite bounded-observation-word theorem. -/
instance shortOutputWordFinite [Finite S] [∀ s t, Finite (Op s t)] (s : S) (n : ℕ) :
    Finite (ShortOutputWord Op s n) := finite_shortOutputWord s n

/-- A finite enumeration for the actual bounded input words. -/
def shortInputWordFintype [Finite S] [∀ s t, Finite (Op s t)] (s : S) (n : ℕ) :
    Fintype (ShortInputWord Op s n) := Fintype.ofFinite _

/-- A finite enumeration for the actual bounded observation words. -/
def shortOutputWordFintype [Finite S] [∀ s t, Finite (Op s t)] (s : S) (n : ℕ) :
    Fintype (ShortOutputWord Op s n) := Fintype.ofFinite _

/-- Increasing a length bound retains the same input word and source sort. -/
def shortInputWordInclusion (s : S) {m n : ℕ} (h : m ≤ n) :
    ShortInputWord Op s m ↪ ShortInputWord Op s n where
  toFun w := ⟨w.1, w.2.trans h⟩
  inj' := by
    intro a b hab
    exact Subtype.ext (congrArg (fun w : ShortInputWord Op s n => w.val) hab)

/-- Increasing a length bound retains the same observation word and target sort. -/
def shortOutputWordInclusion (s : S) {m n : ℕ} (h : m ≤ n) :
    ShortOutputWord Op s m ↪ ShortOutputWord Op s n where
  toFun w := ⟨w.1, w.2.trans h⟩
  inj' := by
    intro a b hab
    exact Subtype.ext (congrArg (fun w : ShortOutputWord Op s n => w.val) hab)

/-- Length-bound inclusion does not change an input word. -/
@[simp] theorem shortInputWordInclusion_val (s : S) {m n : ℕ} (h : m ≤ n)
    (w : ShortInputWord Op s m) : (shortInputWordInclusion s h w).1 = w.1 := rfl

/-- Length-bound inclusion does not change an observation word. -/
@[simp] theorem shortOutputWordInclusion_val (s : S) {m n : ℕ} (h : m ≤ n)
    (w : ShortOutputWord Op s m) : (shortOutputWordInclusion s h w).1 = w.1 := rfl

/-- Append the named operation to an input word; this is the word map of Theorem 6.12. -/
def shortInputWordExtend {s t : S} (e : Op s t) (n : ℕ)
    (w : ShortInputWord Op s n) : ShortInputWord Op t (n + 1) :=
  ⟨⟨w.1.1, Word.snoc w.1.2 e⟩, Nat.add_le_add_right w.2 1⟩

/-- Named-word extension preserves the original input sort. -/
@[simp] theorem shortInputWordExtend_source {s t : S} (e : Op s t) (n : ℕ)
    (w : ShortInputWord Op s n) : (shortInputWordExtend e n w).1.1 = w.1.1 := rfl

/-- Named-word extension has the actual appended path as its word. -/
@[simp] theorem shortInputWordExtend_word {s t : S} (e : Op s t) (n : ℕ)
    (w : ShortInputWord Op s n) :
    (shortInputWordExtend e n w).1.2 = Word.snoc w.1.2 e := rfl

/-- Input columns are bounded input words together with a fixed input basis index. -/
abbrev InputCoordinate (p : S → ℕ) (s : S) (n : ℕ) :=
  Σ w : ShortInputWord Op s n, Fin (p w.1.1)

/-- Observation rows are bounded output words together with a fixed output basis index. -/
abbrev OutputCoordinate (q : S → ℕ) (s : S) (n : ℕ) :=
  Σ w : ShortOutputWord Op s n, Fin (q w.1.1)

/-- The input-coordinate set in Setting 23.7 is finite. -/
instance inputCoordinateFinite [Finite S] [∀ s t, Finite (Op s t)]
    (p : S → ℕ) (s : S) (n : ℕ) : Finite (InputCoordinate (Op := Op) p s n) := by
  change Finite (Σ w : ShortInputWord Op s n, Fin (p w.1.1))
  letI := shortInputWordFintype (Op := Op) s n
  infer_instance

/-- The observation-coordinate set in Setting 23.7 is finite. -/
instance outputCoordinateFinite [Finite S] [∀ s t, Finite (Op s t)]
    (q : S → ℕ) (s : S) (n : ℕ) : Finite (OutputCoordinate (Op := Op) q s n) := by
  change Finite (Σ w : ShortOutputWord Op s n, Fin (q w.1.1))
  letI := shortOutputWordFintype (Op := Op) s n
  infer_instance

/-- Inclusion of shorter input columns, retaining their chosen standard basis indices. -/
def inputCoordinateInclusion (p : S → ℕ) (s : S) {m n : ℕ} (h : m ≤ n)
    (a : InputCoordinate (Op := Op) p s m) : InputCoordinate (Op := Op) p s n :=
  ⟨shortInputWordInclusion s h a.1, a.2⟩

/-- The word-extension map on input columns used to construct the operation equations. -/
def inputCoordinateExtend (p : S → ℕ) {s t : S} (e : Op s t) (n : ℕ)
    (a : InputCoordinate (Op := Op) p s n) : InputCoordinate (Op := Op) p t (n + 1) :=
  ⟨shortInputWordExtend e n a.1, a.2⟩

variable (R : Type*) [CommRing R]

/-- The actual finite free input-word module `P` of Setting 23.7 in basis coordinates. -/
abbrev InputWordModule (p : S → ℕ) (s : S) (n : ℕ) :=
  InputCoordinate (Op := Op) p s n →₀ R

/-- The actual finite free observation-word module `Q` of Setting 23.7 in basis coordinates. -/
abbrev OutputWordModule (q : S → ℕ) (s : S) (n : ℕ) :=
  OutputCoordinate (Op := Op) q s n →₀ R

/-- Inclusion of the finite free modules of shorter input words. -/
def inputWordModuleInclusion (p : S → ℕ) (s : S) {m n : ℕ} (h : m ≤ n) :
    InputWordModule (Op := Op) R p s m →ₗ[R] InputWordModule (Op := Op) R p s n :=
  Finsupp.lmapDomain R R (inputCoordinateInclusion p s h)

/-- The `tau` map of Theorem 6.12, defined on the actual input columns. -/
def inputWordModuleExtend (p : S → ℕ) {s t : S} (e : Op s t) (n : ℕ) :
    InputWordModule (Op := Op) R p s n →ₗ[R] InputWordModule (Op := Op) R p t (n + 1) :=
  Finsupp.lmapDomain R R (inputCoordinateExtend p e n)

/-- The short-word inclusion sends each basis column to that same named column. -/
@[simp] theorem inputWordModuleInclusion_single (p : S → ℕ) (s : S) {m n : ℕ}
    (h : m ≤ n) (a : InputCoordinate (Op := Op) p s m) (r : R) :
    inputWordModuleInclusion R p s h (Finsupp.single a r) =
      Finsupp.single (inputCoordinateInclusion p s h a) r := by
  classical
  simp [inputWordModuleInclusion]

/-- The `tau` map appends the named operation to each basis column. -/
@[simp] theorem inputWordModuleExtend_single (p : S → ℕ) {s t : S} (e : Op s t)
    (n : ℕ) (a : InputCoordinate (Op := Op) p s n) (r : R) :
    inputWordModuleExtend R p e n (Finsupp.single a r) =
      Finsupp.single (inputCoordinateExtend p e n a) r := by
  classical
  simp [inputWordModuleExtend]

/-- The input-word module is finite under the finite-sort and finite-operation hypotheses. -/
theorem inputWordModule_finite [Finite S] [∀ s t, Finite (Op s t)]
    (p : S → ℕ) (s : S) (n : ℕ) : Module.Finite R (InputWordModule (Op := Op) R p s n) := by
  infer_instance

/-- The observation-word module is finite under the same hypotheses. -/
theorem outputWordModule_finite [Finite S] [∀ s t, Finite (Op s t)]
    (q : S → ℕ) (s : S) (n : ℕ) : Module.Finite R (OutputWordModule (Op := Op) R q s n) := by
  infer_instance

/-- Finitely supported input coordinates form a free module over every coefficient ring. -/
theorem inputWordModule_free (p : S → ℕ) (s : S) (n : ℕ) :
    Module.Free R (InputWordModule (Op := Op) R p s n) := by
  infer_instance

/-- Finitely supported observation coordinates form a free module over every coefficient ring. -/
theorem outputWordModule_free (q : S → ℕ) (s : S) (n : ℕ) :
    Module.Free R (OutputWordModule (Op := Op) R q s n) := by
  infer_instance

end

end SHIGURE.MinimalRing
