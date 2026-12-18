import Formal.SHIGURE.Part6.OccurrenceIdentity.AttributeSearch
import Formal.SHIGURE.Part6.OccurrenceIdentity.OptimalAttributes

/-! # Global guarantees for the two optimizations of Theorem 17.11

## Implementation notes

For componentwise comparison every sound product is a competitor, even
one with infinite attribute types. For a given cost the competitors are
the tuples of fiber cardinalities as stated in the text. We use the
executable natural numbers for that comparison and identify them with
the mathematical cardinals separately.
-/

namespace SHIGURE.Occurrence.Enumeration

open Cardinal
universe u v
variable {σ : Signature.{u}} {E W U : σ.SortType → Type u} {P : System (σ := σ) E}
  {V : Vocabulary (σ := σ) E} (I : Enumeration P)
  (p : ∀ s, E s → W s) [∀ s, DecidableEq (W s)]
  [DecidableEq σ.SortType] [∀ s, DecidableEq (E s)]
  (d : ∀ c : Candidate (σ := σ) E, Decidable (∀ t : Test V, Test.Passes c.family t))

/-- Raising the finite result types to the carrier universe does not change the joint kernel. -/
theorem realizes_sizes (c : Candidate (σ := σ) E) (hc : c ∈ I.eligible p d) :
    ∃ (R : σ.SortType → Type u) (b : ∀ s, E s → R s),
      V.SoundProduct P p b ∧ products p b = c.family ∧
      ∀ s, #(R s) = (I.sizes p c s : Cardinal.{u}) := by
  let b := fun s x => ULift.up.{u} (I.codes p c s x)
  have eq : products p b = products p (I.codes p c) := by
    funext s
    apply Setoid.ext
    intro x y
    rw [products, products, joint_iff, joint_iff]
    exact and_congr_right fun _ => ⟨fun h => congrArg ULift.down h, congrArg ULift.up⟩
  rw [(I.codes_sound p d c hc).2] at eq
  refine ⟨_, b, ?_, eq, fun _ => rfl⟩
  unfold Vocabulary.SoundProduct
  rw [eq]
  exact ((I.mem_eligible p d c).mp hc).1

/-- Every sound product is bounded below by a returned minimal tuple. -/
theorem minimal_below {a : ∀ s, E s → U s} (ha : V.SoundProduct P p a) :
    ∃ b ∈ I.minimalFamilies p d, ∀ s, (I.sizes p b s : Cardinal.{u}) ≤ #(U s) := by
  obtain ⟨c, hc, e⟩ := (I.eligible_iff p d (products p a)).mp
    ⟨ha, fun s _ _ h => (ha.bounds.2 s h).1⟩
  obtain ⟨b, hb, hbc⟩ := I.exists_minimal_le p d c hc
  refine ⟨b, hb, fun s => ?_⟩
  have h : (I.sizes p b s : Cardinal.{u}) ≤ I.sizes p c s := Nat.cast_le.mpr (hbc s)
  rw [I.sizes_eq p c] at h
  exact h.trans (realized_lower e.symm s)

/-- Componentwise minimality among all attribute types, not only the enumerated kernels. -/
theorem minimal_global {c} (hc : c ∈ I.minimalFamilies p d) {a : ∀ s, E s → U s}
    (ha : V.SoundProduct P p a)
    (hle : ∀ s, #(U s) ≤ (I.sizes p c s : Cardinal.{u})) :
    ∀ s, #(U s) = (I.sizes p c s : Cardinal.{u}) := by
  obtain ⟨b, hb, h⟩ := I.minimal_below p d ha
  have k : I.sizes p b ≤ I.sizes p c := fun s => Nat.cast_le.mp ((h s).trans (hle s))
  have nlt := ((I.mem_minimalFamilies p d c).mp hc).2 b ((I.mem_minimalFamilies p d b).mp hb).1
  have rev : I.sizes p c ≤ I.sizes p b := by_contra fun hn => nlt (lt_of_le_not_ge k hn)
  exact fun s => le_antisymm (hle s) ((Nat.cast_le.mpr (rev s)).trans (h s))

/-- Every mathematical family satisfying the two filters has a computed tuple. -/
theorem sizes_complete {θ} (hs : V.Sound P θ) (hp : θ ≤ fun s => Setoid.ker (p s)) :
    ∃ c ∈ I.eligible p d, c.family = θ ∧
      ∀ s, (I.sizes p c s : Cardinal.{u}) = capacity (p s) (θ s) := by
  obtain ⟨c, hc, rfl⟩ := (I.eligible_iff p d _).mp ⟨hs, hp⟩
  exact ⟨c, hc, rfl, I.sizes_eq p c⟩

/-- Minimal cost against the tuples of all sound families in (17.6). -/
theorem cheapest_global {L : Type v} [Preorder L] [DecidableLT L]
    (cost : (σ.SortType → ℕ) → L) (cmp : ∀ x y : L, x ≤ y ∨ y ≤ x)
    {c} (hc : c ∈ I.cheapest p d cost)
    {θ} (hs : V.Sound P θ) (hp : θ ≤ fun s => Setoid.ker (p s))
    (n : σ.SortType → ℕ) (hn : ∀ s, (n s : Cardinal.{u}) = capacity (p s) (θ s)) :
    cost (I.sizes p c) ≤ cost n := by
  obtain ⟨b, hb, _, he⟩ := I.sizes_complete p d hs hp
  have eq : n = I.sizes p b := funext fun s => Nat.cast_injective ((hn s).trans (he s).symm)
  rw [eq]
  exact ((I.mem_cheapest p d cost cmp c).mp hc).2 b hb

end SHIGURE.Occurrence.Enumeration
