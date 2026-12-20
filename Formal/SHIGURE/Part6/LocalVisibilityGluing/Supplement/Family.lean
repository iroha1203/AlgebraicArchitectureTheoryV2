import Formal.SHIGURE.Part6.LocalVisibilityGluing.LocalCandidates
import Mathlib.Data.List.Pi

/-! # Enumerating actual tuples of local solutions

Theorem 20.25, construction of finite tables before testing matching.

## Implementation notes

A table may contain repeated entries. Filtering attaches the proof of a
Law to each retained candidate. The dependent Cartesian product then
covers the original tuples, also for an empty index list or an empty
factor. No equality test on the internal candidate objects is used.
-/

namespace SHIGURE.LocalVisibility.Supplement

universe i x z
variable {I : Type i} {X : I → Type x}

/-- Filter a finite table, keeping the evidence for each retained row. -/
def certify {A : Type*} (xs : List A) (p : A → Prop) [DecidablePred p] :
    List {x // p x} :=
  xs.filterMap fun x => if h : p x then some ⟨x, h⟩ else none

/-- The proof carried by a filtered row gives its test automatically. -/
theorem mem_certify {A : Type*} (xs : List A) (p : A → Prop) [DecidablePred p]
    (a : {x // p x}) : a ∈ certify xs p ↔ a.val ∈ xs := by
  rw [certify, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, he⟩
    split at he
    · exact (congrArg Subtype.val (Option.some.inj he)) ▸ hx
    · contradiction
  · intro h
    exact ⟨a.val, h, by rw [dif_pos a.property]⟩

/-- The finite patch and local candidate tables of Theorem 20.25. -/
structure Table (X : I → Type x) where
  /-- The patch enumeration. -/
  patches : List I
  /-- Every patch is enumerated. -/
  cover : ∀ i, i ∈ patches
  /-- The candidate list at a patch, including rejected candidates. -/
  rows : ∀ i, List (X i)
  /-- Every internal candidate occurs. -/
  complete : ∀ i x, x ∈ rows i

namespace Table

variable (T : Table X) {Z : I → Type z} (e : ∀ i, X i → Z i) (ok : ∀ i, Set (Z i))
variable [∀ i, DecidablePred (· ∈ ok i)]

/-- Keep precisely the candidates passing their patch Law. -/
def accepted (i : I) : List (lawful e ok i) :=
  certify (T.rows i) (fun x => e i x ∈ ok i)

/-- Exhaustion of each local solution set. -/
theorem mem_accepted (i : I) (x : lawful e ok i) : x ∈ T.accepted e ok i :=
  (mem_certify (T.rows i) (fun x => e i x ∈ ok i) x).mpr (T.complete i x.val)

variable [DecidableEq I]

/-- Enumerate all tuples of local solutions before comparing any overlap. -/
def families : List (∀ i, lawful e ok i) :=
  (List.pi T.patches (T.accepted e ok)).map fun x i => x i (T.cover i)

/-- Every actual family occurs in the computed product table. -/
theorem mem_families (x : ∀ i, lawful e ok i) : x ∈ T.families e ok := by
  apply List.mem_map.mpr
  exact ⟨fun i _ => x i, (List.mem_pi _ _).mpr (fun i _ => T.mem_accepted e ok i (x i)), rfl⟩

end Table
end SHIGURE.LocalVisibility.Supplement
