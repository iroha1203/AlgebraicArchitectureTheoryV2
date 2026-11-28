import Formal.SHIGURE.Part2.MinimalScheme.Systems
import Formal.SHIGURE.Part2.MinimalRing.FiniteWords

/-!
# Actual sheaf reachability and observation maps

For Setting 23.7, input words index coproducts of the actual fixed input
sheaves, and observation words index products of the fixed output sheaves.
Their universal properties define the reachability and observation maps.
The short-word inclusions and the named-word extension in Theorem 6.12
intertwine these maps with the operations of the given sheaf system.

## Implementation notes

The word modules below are mathlib coproducts and products in the actual
category `X.Modules`. They are not coefficient modules masquerading as
sheaves. The index maps are those of the existing typed paths. Comparison
with finite free coordinates on affine charts can therefore be proved
using their actual universal properties.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal

noncomputable section

universe u

variable {S : Type u} (X : Scheme.{u}) (Op : S → S → Type u)

/-- The actual coproduct of all input-word copies of the fixed input sheaves. -/
abbrev allInputModule (p : S → ℕ) (s : S) : X.Modules :=
  ∐ (fun w : InputWord Op s => freeModule X (p w.1))

/-- The actual coproduct of input sheaves indexed by words of bounded length. -/
abbrev boundedInputModule (p : S → ℕ) (s : S) (n : ℕ) : X.Modules :=
  ∐ (fun w : ShortInputWord Op s n => freeModule X (p w.1.1))

/-- The actual product of all output-word copies of the fixed output sheaves. -/
abbrev allOutputModule (q : S → ℕ) (s : S) : X.Modules :=
  ∏ᶜ (fun w : OutputWord Op s => freeModule X (q w.1))

/-- The actual product of output sheaves indexed by words of bounded length. -/
abbrev boundedOutputModule (q : S → ℕ) (s : S) (n : ℕ) : X.Modules :=
  ∏ᶜ (fun w : ShortOutputWord Op s n => freeModule X (q w.1.1))

variable {X Op} {p q : S → ℕ}

/-- All-word reachability sends a word summand through its actual input and operations. -/
def allWordReachMap (A : LinearSystem X Op p q) (s : S) :
    allInputModule X Op p s ⟶ A.carrier s :=
  Sigma.desc (fun w => A.input w.1 ≫ evaluate A w.2)

/-- Bounded reachability uses the actual summands for words of length at most `n`. -/
def boundedWordReachMap (A : LinearSystem X Op p q) (s : S) (n : ℕ) :
    boundedInputModule X Op p s n ⟶ A.carrier s :=
  Sigma.desc (fun w => A.input w.1.1 ≫ evaluate A w.1.2)

/-- All-word observation has its actual word-then-output map at every product projection. -/
def allWordObservationMap (A : LinearSystem X Op p q) (s : S) :
    A.carrier s ⟶ allOutputModule X Op q s :=
  Pi.lift (fun w => evaluate A w.2 ≫ A.observe w.1)

/-- Bounded observation uses the actual product projections for short output words. -/
def boundedObservationMap (A : LinearSystem X Op p q) (s : S) (n : ℕ) :
    A.carrier s ⟶ boundedOutputModule X Op q s n :=
  Pi.lift (fun w => evaluate A w.1.2 ≫ A.observe w.1.1)

/-- The all-word reachability map has the stated actual input map on each coproduct summand. -/
@[simp, reassoc (attr := simp)] theorem ι_allWordReachMap
    (A : LinearSystem X Op p q) (s : S) (w : InputWord Op s) :
    Sigma.ι (fun v : InputWord Op s => freeModule X (p v.1)) w ≫ allWordReachMap A s =
      A.input w.1 ≫ evaluate A w.2 := by
  simp [allWordReachMap]

/-- The bounded reachability map has the actual input-word map on each short summand. -/
@[simp, reassoc (attr := simp)] theorem ι_boundedWordReachMap
    (A : LinearSystem X Op p q) (s : S) (n : ℕ)
    (w : ShortInputWord Op s n) :
    Sigma.ι (fun v : ShortInputWord Op s n => freeModule X (p v.1.1)) w ≫
        boundedWordReachMap A s n = A.input w.1.1 ≫ evaluate A w.1.2 := by
  simp [boundedWordReachMap]

/-- The all-word observation map has the actual word-output map at each projection. -/
@[simp, reassoc (attr := simp)] theorem allWordObservationMap_π
    (A : LinearSystem X Op p q) (s : S)
    (w : OutputWord Op s) :
    allWordObservationMap A s ≫ Pi.π (fun v : OutputWord Op s => freeModule X (q v.1)) w =
      evaluate A w.2 ≫ A.observe w.1 := by
  simp [allWordObservationMap]

/-- The bounded observation map has the actual word-output map at each short projection. -/
@[simp, reassoc (attr := simp)] theorem boundedObservationMap_π
    (A : LinearSystem X Op p q) (s : S) (n : ℕ)
    (w : ShortOutputWord Op s n) :
    boundedObservationMap A s n ≫
        Pi.π (fun v : ShortOutputWord Op s n => freeModule X (q v.1.1)) w =
      evaluate A w.1.2 ≫ A.observe w.1.1 := by
  simp [boundedObservationMap]

variable (X Op)

/-- The short-word coproduct maps to the all-word coproduct by its actual word inclusions. -/
def boundedInputToAll (p : S → ℕ) (s : S) (n : ℕ) :
    boundedInputModule X Op p s n ⟶ allInputModule X Op p s :=
  Sigma.desc (fun w => Sigma.ι (fun v : InputWord Op s => freeModule X (p v.1)) w.1)

/-- Enlarging the length bound includes each actual summand at the unchanged input word. -/
def boundedInputInclusion (p : S → ℕ) (s : S) {m n : ℕ} (h : m ≤ n) :
    boundedInputModule X Op p s m ⟶ boundedInputModule X Op p s n :=
  Sigma.desc (fun w =>
    Sigma.ι (fun v : ShortInputWord Op s n => freeModule X (p v.1.1))
      (MinimalRing.shortInputWordInclusion s h w))

/-- The `tau` map of Theorem 6.12 extends each actual input-word summand by one named operation. -/
def boundedInputExtend (p : S → ℕ) {s t : S} (e : Op s t) (n : ℕ) :
    boundedInputModule X Op p s n ⟶ boundedInputModule X Op p t (n + 1) :=
  Sigma.desc (fun w =>
    Sigma.ι (fun v : ShortInputWord Op t (n + 1) => freeModule X (p v.1.1))
      (MinimalRing.shortInputWordExtend e n w))

/-- The all-word observation product maps to its actual bounded-word projections. -/
def allOutputToBounded (q : S → ℕ) (s : S) (n : ℕ) :
    allOutputModule X Op q s ⟶ boundedOutputModule X Op q s n :=
  Pi.lift (fun w => Pi.π (fun v : OutputWord Op s => freeModule X (q v.1)) w.1)

/-- Restrict a larger observation product to the same words with the shorter bound. -/
def boundedOutputRestriction (q : S → ℕ) (s : S) {m n : ℕ} (h : m ≤ n) :
    boundedOutputModule X Op q s n ⟶ boundedOutputModule X Op q s m :=
  Pi.lift (fun w =>
    Pi.π (fun v : ShortOutputWord Op s n => freeModule X (q v.1.1))
      (MinimalRing.shortOutputWordInclusion s h w))

variable {X Op}

/-- Each short input summand keeps its actual word under inclusion into all words. -/
@[simp, reassoc (attr := simp)] theorem ι_boundedInputToAll (s : S) (n : ℕ)
    (w : ShortInputWord Op s n) :
    Sigma.ι (fun v : ShortInputWord Op s n => freeModule X (p v.1.1)) w ≫
        boundedInputToAll X Op p s n =
      Sigma.ι (fun v : InputWord Op s => freeModule X (p v.1)) w.1 := by
  simp [boundedInputToAll]

/-- Enlarging the length bound keeps the actual named input summand. -/
@[simp, reassoc (attr := simp)] theorem ι_boundedInputInclusion (s : S)
    {m n : ℕ} (h : m ≤ n) (w : ShortInputWord Op s m) :
    Sigma.ι (fun v : ShortInputWord Op s m => freeModule X (p v.1.1)) w ≫
        boundedInputInclusion X Op p s h =
      Sigma.ι (fun v : ShortInputWord Op s n => freeModule X (p v.1.1))
        (MinimalRing.shortInputWordInclusion s h w) := by
  simp [boundedInputInclusion]

/-- Named-word extension acts on each actual input summand by appending that operation. -/
@[simp, reassoc (attr := simp)] theorem ι_boundedInputExtend {s t : S} (e : Op s t)
    (n : ℕ) (w : ShortInputWord Op s n) :
    Sigma.ι (fun v : ShortInputWord Op s n => freeModule X (p v.1.1)) w ≫
        boundedInputExtend X Op p e n =
      Sigma.ι (fun v : ShortInputWord Op t (n + 1) => freeModule X (p v.1.1))
        (MinimalRing.shortInputWordExtend e n w) := by
  simp [boundedInputExtend]

/-- Projection to a short output word agrees with that word's actual all-word projection. -/
@[simp, reassoc (attr := simp)] theorem allOutputToBounded_π (s : S) (n : ℕ)
    (w : ShortOutputWord Op s n) :
    allOutputToBounded X Op q s n ≫
        Pi.π (fun v : ShortOutputWord Op s n => freeModule X (q v.1.1)) w =
      Pi.π (fun v : OutputWord Op s => freeModule X (q v.1)) w.1 := by
  simp [allOutputToBounded]

/-- Restricting the word bound reads the same actual output projection. -/
@[simp, reassoc (attr := simp)] theorem boundedOutputRestriction_π (s : S)
    {m n : ℕ} (h : m ≤ n) (w : ShortOutputWord Op s m) :
    boundedOutputRestriction X Op q s h ≫
        Pi.π (fun v : ShortOutputWord Op s m => freeModule X (q v.1.1)) w =
      Pi.π (fun v : ShortOutputWord Op s n => freeModule X (q v.1.1))
        (MinimalRing.shortOutputWordInclusion s h w) := by
  simp [boundedOutputRestriction]

/-- Restricting all-word reachability to the actual bounded coproduct recovers bounded reachability. -/
theorem boundedInputToAll_reach (A : LinearSystem X Op p q) (s : S) (n : ℕ) :
    boundedInputToAll X Op p s n ≫ allWordReachMap A s = boundedWordReachMap A s n := by
  apply Sigma.hom_ext
  intro w
  simp

/-- The actual bounded reachability maps agree along the short-word inclusions. -/
theorem boundedInputInclusion_reach (A : LinearSystem X Op p q)
    (s : S) {m n : ℕ} (h : m ≤ n) :
    boundedInputInclusion X Op p s h ≫ boundedWordReachMap A s n =
      boundedWordReachMap A s m := by
  apply Sigma.hom_ext
  intro w
  simp

/-- The actual short-word extension intertwines reachability with the named sheaf operation. -/
theorem boundedInputExtend_reach (A : LinearSystem X Op p q)
    {s t : S} (e : Op s t) (n : ℕ) :
    boundedInputExtend X Op p e n ≫ boundedWordReachMap A t (n + 1) =
      boundedWordReachMap A s n ≫ A.operation e := by
  apply Sigma.hom_ext
  intro w
  simp [evaluate_snoc,
    MinimalRing.shortInputWordExtend]

/-- The all-word observation map recovers the actual bounded observation after projection. -/
theorem observation_allOutputToBounded (A : LinearSystem X Op p q) (s : S) (n : ℕ) :
    allWordObservationMap A s ≫ allOutputToBounded X Op q s n =
      boundedObservationMap A s n := by
  apply Pi.hom_ext
  intro w
  simp [Category.assoc]

/-- The actual bounded observation maps agree under restriction of the word bound. -/
theorem observation_boundedOutputRestriction (A : LinearSystem X Op p q)
    (s : S) {m n : ℕ} (h : m ≤ n) :
    boundedObservationMap A s n ≫ boundedOutputRestriction X Op q s h =
      boundedObservationMap A s m := by
  apply Pi.hom_ext
  intro w
  simp [Category.assoc]

end

end SHIGURE.MinimalScheme
