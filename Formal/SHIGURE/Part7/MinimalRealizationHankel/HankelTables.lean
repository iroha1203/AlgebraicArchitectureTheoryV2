import Formal.SHIGURE.Part2.MinimalScheme.WordMaps

/-!
# Finite Hankel maps of typed paths

Theorems 23.9 and 23.10 use the same two maps, first formed from a
realization and then from a proposed table. They have the bounded word
modules of Setting 23.7 as their actual source and target.

## Implementation notes

A table stores one sheaf map per typed path, before taking any quotient
by Laws. Keeping independent arrays for each cut of a path would lose
the equalities needed for the shift argument. The bound is written
`2 * d + 1` so that no subtraction enters the indexing of the products.
At positive total rank, `d = N - 1` gives exactly `2 * N - 1`.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u} {X : Scheme.{u}}
variable {p q : S → ℕ} {d : ℕ}

/-- Public map of an arbitrary typed path, with the fixed ports of Setting 23.7. -/
def publicWord (A : LinearSystem X Op p q) {s t : S} (w : Word Op s t) :
    freeModule X (p s) ⟶ freeModule X (q t) :=
  A.input s ≫ evaluate A w ≫ A.observe t

/-- The unshifted map of Theorem 23.9 factors through the actual state sheaf. -/
def hankelMap (A : LinearSystem X Op p q) (s : S) (d : ℕ) :
    boundedInputModule X Op p s d ⟶ boundedOutputModule X Op q s d :=
  boundedWordReachMap A s d ≫ boundedObservationMap A s d

/-- The second map of Theorem 23.9 inserts one named operation at the cut. -/
def shiftedHankelMap (A : LinearSystem X Op p q) {s t : S} (e : Op s t) (d : ℕ) :
    boundedInputModule X Op p s d ⟶ boundedOutputModule X Op q t d :=
  boundedWordReachMap A s d ≫ A.operation e ≫ boundedObservationMap A t d

/-- Raw public data for Theorem 23.10. No carrier, factorization or realization is specified. -/
structure HankelTable (X : Scheme.{u}) (Op : S → S → Type u) (p q : S → ℕ) (d : ℕ) where
  /-- One map on the fixed ports for each path of length at most `2 * d + 1`. -/
  entry : ∀ {s t}, (w : Word Op s t) → w.length ≤ 2 * d + 1 →
    (freeModule X (p s) ⟶ freeModule X (q t))

/-- The public data supplied by a realization at the chosen cutoff. -/
def publicTable (A : LinearSystem X Op p q) (d : ℕ) : HankelTable X Op p q d where
  entry w _ := publicWord A w

/-- Evaluation API for the table of an existing realization. -/
theorem publicTable_entry (A : LinearSystem X Op p q) {s t : S} (w : Word Op s t)
    (hw : w.length ≤ 2 * d + 1) : (publicTable A d).entry w hw = publicWord A w := rfl

/-- A bounded word column in the coproduct from Setting 23.7. -/
abbrev wordColumn (X : Scheme.{u}) (p : S → ℕ) {s : S} (w : ShortInputWord Op s d) :
    freeModule X (p w.1.1) ⟶ boundedInputModule X Op p s d :=
  Sigma.ι (fun u : ShortInputWord Op s d => freeModule X (p u.1.1)) w

/-- A bounded word row in the product from Setting 23.7. -/
abbrev wordRow (X : Scheme.{u}) (q : S → ℕ) {s : S} (v : ShortOutputWord Op s d) :
    boundedOutputModule X Op q s d ⟶ freeModule X (q v.1.1) :=
  Pi.π (fun u : ShortOutputWord Op s d => freeModule X (q u.1.1)) v

namespace HankelTable

/-- Entrywise equality identifies the entire table, including all occurrences of each path. -/
@[ext] theorem ext {a b : HankelTable X Op p q d}
    (h : ∀ {s t} (w : Word Op s t) (hw), a.entry w hw = b.entry w hw) : a = b := by
  cases a
  cases b
  congr
  funext s t w hw
  exact h w hw

/-- The two short words yield a path of length at most `2 * d`. -/
theorem append_length_le {s : S} (w : ShortInputWord Op s d) (v : ShortOutputWord Op s d) :
    (w.1.2.append v.1.2).length ≤ 2 * d := by
  rw [Word.length_append, two_mul]
  exact Nat.add_le_add w.2 v.2

/-- Inserting one operation costs at most one additional letter. -/
theorem shifted_length_le {s t : S} (e : Op s t)
    (w : ShortInputWord Op s d) (v : ShortOutputWord Op t d) :
    ((w.1.2.snoc e).append v.1.2).length ≤ 2 * d + 1 := by
  rw [Word.length_append, two_mul]
  change w.1.2.length + 1 + v.1.2.length ≤ d + d + 1
  rw [Nat.add_right_comm]
  exact Nat.add_le_add_right (Nat.add_le_add w.2 v.2) 1

/-- Theorem 23.10 forms the unshifted map from the proposed values of concatenated paths. -/
def hankelMap (a : HankelTable X Op p q d) (s : S) :
    boundedInputModule X Op p s d ⟶ boundedOutputModule X Op q s d :=
  Sigma.desc fun w : ShortInputWord Op s d =>
    Pi.lift fun v : ShortOutputWord Op s d =>
      a.entry (w.1.2.append v.1.2) (Nat.le.step (append_length_le w v))

/-- Theorem 23.10 forms the shifted map using the same table of paths. -/
def shiftedHankelMap (a : HankelTable X Op p q d) {s t : S} (e : Op s t) :
    boundedInputModule X Op p s d ⟶ boundedOutputModule X Op q t d :=
  Sigma.desc fun w : ShortInputWord Op s d =>
    Pi.lift fun v : ShortOutputWord Op t d =>
      a.entry ((w.1.2.snoc e).append v.1.2) (shifted_length_le e w v)

/-- Reading a column and row of the unshifted map recovers their common path entry. -/
theorem hankelMap_component (a : HankelTable X Op p q d) {s : S}
    (w : ShortInputWord Op s d) (v : ShortOutputWord Op s d) :
    wordColumn X p w ≫ a.hankelMap s ≫ wordRow X q v =
      a.entry (w.1.2.append v.1.2) (Nat.le.step (append_length_le w v)) := by
  simp only [wordColumn, wordRow, hankelMap, Sigma.ι_desc_assoc, Pi.lift_π]

/-- Reading a column and row of the shifted map inserts precisely its named operation. -/
theorem shiftedHankelMap_component (a : HankelTable X Op p q d) {s t : S}
    (e : Op s t) (w : ShortInputWord Op s d) (v : ShortOutputWord Op t d) :
    wordColumn X p w ≫ a.shiftedHankelMap e ≫ wordRow X q v =
      a.entry ((w.1.2.snoc e).append v.1.2) (shifted_length_le e w v) := by
  simp only [wordColumn, wordRow, shiftedHankelMap, Sigma.ι_desc_assoc, Pi.lift_π]

/-- Split a path without changing either endpoint. The two prescribed
bounds may differ by one when the last letter of the prefix is the shift. -/
theorem split {s t : S} (w : Word Op s t) (l r : ℕ) (hw : w.length ≤ l + r) :
    ∃ (m : S) (u : Word Op s m) (v : Word Op m t),
      u.length ≤ l ∧ v.length ≤ r ∧ u.append v = w := by
  induction w generalizing r with
  | nil => exact ⟨s, .nil s, .nil s, Nat.zero_le _, Nat.zero_le _, rfl⟩
  | @snoc t z w e ih =>
    cases r with
    | zero => exact ⟨z, w.snoc e, .nil z, hw, le_rfl, rfl⟩
    | succ r =>
      obtain ⟨m, u, v, hu, hv, he⟩ := ih r (Nat.le_of_succ_le_succ hw)
      exact ⟨m, u, v.snoc e, hu, Nat.succ_le_succ hv, congrArg (fun y => y.snoc e) he⟩

/-- Equality of the two Hankel maps recovers every entry through length
`2*d + 1`, including the empty path and the top length at `d = 0`. -/
theorem ext_of_hankel {a b : HankelTable X Op p q d}
    (h : ∀ s, a.hankelMap s = b.hankelMap s)
    (k : ∀ {s t} (e : Op s t), a.shiftedHankelMap e = b.shiftedHankelMap e) :
    a = b := by
  apply ext
  intro s t w hw
  obtain ⟨m, u, v, hu, hv, rfl⟩ := split w (d + 1) d (by omega)
  let j : ShortOutputWord Op m d := ⟨⟨t, v⟩, hv⟩
  cases u with
  | nil =>
    let i : ShortInputWord Op s d := ⟨⟨s, .nil s⟩, Nat.zero_le _⟩
    have he := congrArg (fun f => wordColumn X p i ≫ f ≫ wordRow X q j) (h s)
    exact (a.hankelMap_component i j).symm.trans (he.trans (b.hankelMap_component i j))
  | @snoc n m u e =>
    let i : ShortInputWord Op n d := ⟨⟨s, u⟩, Nat.le_of_succ_le_succ hu⟩
    have he := congrArg (fun f => wordColumn X p i ≫ f ≫ wordRow X q j) (k e)
    exact (a.shiftedHankelMap_component e i j).symm.trans
      (he.trans (b.shiftedHankelMap_component e i j))


end HankelTable

/-- Evaluate a concatenation by composing the two actual maps of state sheaves. -/
theorem evaluate_append (A : LinearSystem X Op p q) {s t z : S}
    (w : Word Op s t) (v : Word Op t z) :
    evaluate A (w.append v) = evaluate A w ≫ evaluate A v := by
  induction v with
  | nil => rw [Word.append_nil, evaluate_nil, Category.comp_id]
  | snoc v e ih =>
    rw [Word.append_snoc, evaluate_snoc, evaluate_snoc, ih, Category.assoc]

/-- The unshifted map reads the public value of the concatenated column and row. -/
theorem hankelMap_component (A : LinearSystem X Op p q) {s : S}
    (w : ShortInputWord Op s d) (v : ShortOutputWord Op s d) :
    wordColumn X p w ≫ hankelMap A s d ≫ wordRow X q v =
      publicWord A (w.1.2.append v.1.2) := by
  simp only [wordColumn, wordRow, hankelMap, Category.assoc, ι_boundedWordReachMap_assoc,
    boundedObservationMap_π, publicWord, evaluate_append]

/-- The shifted map reads the public value with its named operation inserted. -/
theorem shiftedHankelMap_component (A : LinearSystem X Op p q) {s t : S}
    (e : Op s t) (w : ShortInputWord Op s d) (v : ShortOutputWord Op t d) :
    wordColumn X p w ≫ shiftedHankelMap A e d ≫ wordRow X q v =
      publicWord A ((w.1.2.snoc e).append v.1.2) := by
  simp only [wordColumn, wordRow, shiftedHankelMap, Category.assoc,
    ι_boundedWordReachMap_assoc, boundedObservationMap_π, publicWord,
    evaluate_append, evaluate_snoc]

/-- The table construction agrees with the factorization through the original states. -/
theorem publicTable_hankelMap (A : LinearSystem X Op p q) (s : S) (d : ℕ) :
    (publicTable A d).hankelMap s = hankelMap A s d := by
  apply Sigma.hom_ext
  intro w
  apply Pi.hom_ext
  intro v
  rw [Category.assoc, Category.assoc]
  exact ((publicTable A d).hankelMap_component w v).trans (hankelMap_component A w v).symm

/-- The same comparison for the map with an inserted primitive operation. -/
theorem publicTable_shiftedHankelMap (A : LinearSystem X Op p q) {s t : S}
    (e : Op s t) (d : ℕ) :
    (publicTable A d).shiftedHankelMap e = shiftedHankelMap A e d := by
  apply Sigma.hom_ext
  intro w
  apply Pi.hom_ext
  intro v
  rw [Category.assoc, Category.assoc]
  exact ((publicTable A d).shiftedHankelMap_component e w v).trans
    (shiftedHankelMap_component A e w v).symm

end

end SHIGURE.MinimalScheme
