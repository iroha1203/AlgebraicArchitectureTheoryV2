import Formal.SHIGURE.Part6.OccurrenceIdentity.EvaluationTests

/-! # Enumerating evaluation tests in Proposition 17.8

## Implementation notes

In the finite vocabulary case, subsets carry their argument lists since the
set of all such lists can be infinite. Readings use the existing finite list
of sorts. Both enumerations retain input order and allow duplicates, avoiding
equality tests on predicates or functions. Each test carries its input data
and the corresponding membership proof from Definition 17.4.
-/

namespace SHIGURE.Occurrence

universe u

variable {σ : Signature.{u}} {E : σ.SortType → Type u} {P : System (σ := σ) E}

/-- The finite vocabulary input of Proposition 17.8. Only the designated
subsets and readings need to be supplied, independently of the candidates. -/
structure Vocabulary.Lists (V : Vocabulary (σ := σ) E) where
  /-- The typed subsets in condition 2 of Definition 17.4. -/
  subsets : List (Σ Γ, V.subsets Γ)
  /-- The permitted readings in condition 3 of Definition 17.4. -/
  uses : ∀ s, List (V.uses s)
  /-- Each designated subset occurs with its argument list. -/
  mem_subsets : ∀ Γ (Q : V.subsets Γ), ⟨Γ, Q⟩ ∈ subsets
  /-- Each permitted reading occurs at its sort. -/
  mem_uses : ∀ s (c : V.uses s), c ∈ uses s

namespace Enumeration

variable (I : Enumeration P)

/-- All assignments from the occurrences of Proposition 17.3, including the empty product. -/
def tuples : (Γ : List σ.SortType) → List (Assignment E Γ)
  | [] => [.empty]
  | s :: Γ => (I.values s).flatMap fun x => (tuples Γ).map (Assignment.cons x)

/-- Every typed assignment occurs in the finite Cartesian product used by the
subset and one-coordinate tests of Proposition 17.8. -/
theorem mem_tuples {Γ : List σ.SortType} (x : Assignment E Γ) :
    x ∈ I.tuples Γ := by
  induction Γ with
  | nil => exact List.mem_singleton.mpr x.eq_empty
  | cons s Γ ih =>
    rw [tuples]
    exact List.mem_flatMap.mpr ⟨x.head, I.mem_values s _,
      List.mem_map.mpr ⟨x.tail, ih _, x.cons_head_tail⟩⟩

variable {V : Vocabulary (σ := σ) E} (L : V.Lists)

/-- Generate all comparisons in conditions 2 and 3 of Definition 17.4.
Each occurrence gets one syntax check and one comparison with each peer. -/
def tests : List (Test V) :=
  (L.subsets.flatMap fun q =>
    let xs := I.tuples q.1
    xs.flatMap fun x => xs.map (Test.subset q.1 q.2.val q.2.property x)) ++
  I.sorts.flatMap fun s => (L.uses s).flatMap fun c =>
    (I.values s).flatMap fun x =>
      Test.syntaxEval s c.val c.property x ::
        (I.values s).map (Test.reading s c.val c.property x)

/-- Completeness of the finite comparisons for Proposition 17.8. This lets a
search over `tests` discharge the universal quantifier in `Test.sound_iff`. -/
theorem mem_tests (t : Test V) : t ∈ I.tests L := by
  cases t with
  | subset Γ Q hQ x y =>
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨⟨Γ, Q, hQ⟩, L.mem_subsets Γ _, List.mem_flatMap.mpr
        ⟨x, I.mem_tuples x, List.mem_map_of_mem (I.mem_tuples y)⟩⟩)
  | reading s c hc x y =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, I.mem_sorts s,
      List.mem_flatMap.mpr ⟨⟨c, hc⟩, L.mem_uses s _, List.mem_flatMap.mpr
        ⟨x, I.mem_values s x, .tail _ (List.mem_map_of_mem (I.mem_values s y))⟩⟩⟩)
  | syntaxEval s c hc x =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, I.mem_sorts s,
      List.mem_flatMap.mpr ⟨⟨c, hc⟩, L.mem_uses s _, List.mem_flatMap.mpr
        ⟨x, I.mem_values s x, .head _⟩⟩⟩)

end Enumeration
end SHIGURE.Occurrence
