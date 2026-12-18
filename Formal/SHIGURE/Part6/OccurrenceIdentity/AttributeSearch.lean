import Formal.SHIGURE.Part6.OccurrenceIdentity.InitialSearch
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteCapacity
import Formal.SHIGURE.Part6.OccurrenceIdentity.Undominated

/-! # Finite optimization over entire sound families (Theorem 17.11)

## Implementation notes

The list retains each family, avoiding any need to reconstruct its relation
from the cost. Both the tuple and the realizing functions are computable from
a candidate. The objective is evaluated on the minimal tuple for that family,
as in the proof of Theorem 17.11. No monotonicity of a scalar cost is needed.
-/

namespace SHIGURE.Occurrence.Enumeration

open Cardinal
universe u v
variable {σ : Signature.{u}} {E W : σ.SortType → Type u} {P : System (σ := σ) E}
  {V : Vocabulary (σ := σ) E} (I : Enumeration P)
  (p : ∀ s, E s → W s) [∀ s, DecidableEq (W s)]

/-- All cardinalities for the same candidate. -/
def sizes (c : Candidate (σ := σ) E) (s : σ.SortType) : ℕ :=
  letI := c.decideRel
  finiteCapacity (I.values s) (p s) (c.family s)

/-- Attributes realizing the computed tuple. -/
def codes (c : Candidate (σ := σ) E) (s) : E s → Fin (I.sizes p c s) :=
  letI := c.decideRel
  finiteCode (I.values s) (p s) (c.family s) (I.mem_values s)

/-- The numbers returned are precisely the cardinals in Theorem 17.11. -/
theorem sizes_eq (c : Candidate (σ := σ) E) (s) :
    (I.sizes p c s : Cardinal.{u}) = capacity (p s) (c.family s) :=
  letI := c.decideRel
  finiteCapacity_eq (I.values s) (p s) (c.family s) (I.mem_values s)

/-- Decide strict componentwise improvement using the given list of sorts. -/
def compareSizes (x y : σ.SortType → ℕ) : Decidable (x < y) :=
  decidable_of_iff ((∀ s ∈ I.sorts, x s ≤ y s) ∧ ¬ ∀ s ∈ I.sorts, y s ≤ x s) (by
    simp only [I.mem_sorts, true_implies, lt_iff_le_not_ge]
    rfl)

variable [DecidableEq σ.SortType] [∀ s, DecidableEq (E s)]
  (d : ∀ c : Candidate (σ := σ) E, Decidable (∀ t : Test V, Test.Passes c.family t))

/-- A retained candidate and its tuple can be used together with their actual attributes. -/
theorem codes_sound (c : Candidate (σ := σ) E) (hc : c ∈ I.eligible p d) :
    V.SoundProduct P p (I.codes p c) ∧ products p (I.codes p c) = c.family := by
  obtain ⟨hs, hp⟩ := (I.mem_eligible p d c).mp hc
  letI := c.decideRel
  have eq : products p (I.codes p c) = c.family := funext fun s =>
    (joint_finiteCode (I.values s) (p s) (c.family s) (I.mem_values s)).trans
      (inf_eq_right.mpr (hp s))
  exact ⟨show V.Sound P (products p (I.codes p c)) from eq.symm ▸ hs, eq⟩

/-- Keep every componentwise minimal tuple together with the realizing family. -/
def minimalFamilies : List (Candidate (σ := σ) E) :=
  letI := I.compareSizes
  undominated (fun a b => I.sizes p a < I.sizes p b) (I.eligible p d)

/-- Exact test for a minimal feasible tuple, including ties. -/
theorem mem_minimalFamilies (c : Candidate (σ := σ) E) :
    c ∈ I.minimalFamilies p d ↔
    c ∈ I.eligible p d ∧ ∀ b ∈ I.eligible p d, ¬ I.sizes p b < I.sizes p c := by
  letI := I.compareSizes
  exact mem_undominated _ _ _

/-- Every feasible tuple dominates a returned tuple from a single family. -/
theorem exists_minimal_le (c : Candidate (σ := σ) E) (hc : c ∈ I.eligible p d) :
    ∃ b ∈ I.minimalFamilies p d, I.sizes p b ≤ I.sizes p c := by
  letI := I.compareSizes
  obtain ⟨b, hb, e⟩ := exists_undominated_le (fun a b => I.sizes p a < I.sizes p b)
    (I.eligible p d) (fun _ => lt_irrefl _) (fun _ _ _ => lt_trans) c hc
  exact ⟨b, hb, e.elim (fun h => h ▸ le_rfl) le_of_lt⟩

variable {L : Type v} [Preorder L] [DecidableLT L] (cost : (σ.SortType → ℕ) → L)

/-- Cost minimization among the tuples of Theorem 17.11. -/
def cheapest : List (Candidate (σ := σ) E) :=
  undominated (fun a b => cost (I.sizes p a) < cost (I.sizes p b)) (I.eligible p d)

/-- A comparable cost gives a global minimum. The check retains all ties. -/
theorem mem_cheapest (cmp : ∀ x y : L, x ≤ y ∨ y ≤ x) (c : Candidate (σ := σ) E) :
    c ∈ I.cheapest p d cost ↔ c ∈ I.eligible p d ∧
      ∀ b ∈ I.eligible p d, cost (I.sizes p c) ≤ cost (I.sizes p b) := by
  rw [cheapest, mem_undominated]
  exact and_congr_right fun _ =>
    ⟨fun h b hb => (cmp _ _).elim id fun e =>
      by_contra fun hn => h b hb (lt_of_le_not_ge e hn),
      fun h b hb hlt => (not_le_of_gt hlt) (h b hb)⟩

/-- A nonempty feasible list always yields an optimal family for a comparable cost. -/
theorem exists_cheapest (h : I.eligible p d ≠ []) : ∃ c, c ∈ I.cheapest p d cost :=
  exists_undominated _ _ (fun _ => lt_irrefl _) (fun _ _ _ => lt_trans) h

end SHIGURE.Occurrence.Enumeration
