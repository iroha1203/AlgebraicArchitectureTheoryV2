import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Count
import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-! # Observing a group action

Theorem 20.7(1)–(2). The unknown ranges over all of a group, with
no finiteness, faithfulness or transitivity requirement on its action.

## Implementation notes

The pointwise stabilizer of a set is mathlib's `fixingSubgroup`. We
compare membership in it to membership in individual stabilizers.
The static criterion uses the proposition of membership directly.
The adaptive procedure returns a Boolean and its specification is an
equivalence, so a decidable membership test is only needed for the
finite algorithm.
-/

namespace SHIGURE.Query.Decision.Action

universe u v
variable (G : Type u) (X : Type v) [Group G] [MulAction G X]

/-- §20.4. The reply to the query at a point is its exact image. -/
def imageAt (x : X) (g : G) : X := g • x

variable {G X}

/-- §20.4. A Boolean answer is valid exactly when it reports membership. -/
def membership (Γ : Subgroup G) (g : G) (b : Bool) : Prop :=
  b = true ↔ g ∈ Γ

/-- API for comparing the membership specification to an effective table lookup. -/
theorem membership_iff_decide (Γ : Subgroup G) [DecidablePred (· ∈ Γ)] (g : G) (b : Bool) :
    membership Γ g b ↔ b = decide (g ∈ Γ) := by
  rw [Bool.eq_iff_iff]
  simp only [membership, decide_eq_true_eq]

/-- §20.4. The pointwise stabilizer is the intersection of the
ordinary point stabilizers. -/
theorem fixing_eq_iInf (G : Type u) [Group G] [MulAction G X] (s : Set X) :
    fixingSubgroup G s = ⨅ x : s, MulAction.stabilizer G x.val := by
  ext g
  rw [mem_fixingSubgroup_iff, Subgroup.mem_iInf]
  exact ⟨fun h x => MulAction.mem_stabilizer_iff.mpr (h x x.property),
    fun h x hx => MulAction.mem_stabilizer_iff.mp (h ⟨x, hx⟩)⟩

/-- §20.4. Two inputs have the same restricted action exactly when their
relative element fixes the query set pointwise. -/
theorem observe_eq_iff_fixing {s : Set X} {g h : G} :
    observe (imageAt G X) s g = observe (imageAt G X) s h ↔
      h⁻¹ * g ∈ fixingSubgroup G s := by
  rw [observe_eq_iff, mem_fixingSubgroup_iff]
  simp only [imageAt, mul_smul, inv_smul_eq_iff]

/-- API for the reference input in Theorem 20.7. -/
theorem observe_one_eq_iff {s : Set X} {g : G} :
    observe (imageAt G X) s 1 = observe (imageAt G X) s g ↔ g ∈ fixingSubgroup G s := by
  rw [eq_comm, observe_eq_iff_fixing, inv_one, one_mul]

/-- §20.4. Under the stabilizer inclusion, membership agrees on every fiber. -/
theorem mem_iff_of_observe_eq {s : Set X} {Γ : Subgroup G} {g h : G}
    (le : fixingSubgroup G s ≤ Γ)
    (e : observe (imageAt G X) s g = observe (imageAt G X) s h) :
    g ∈ Γ ↔ h ∈ Γ := by
  have k := le (observe_eq_iff_fixing.mp e)
  exact ⟨fun hg => Γ.inv_mem_iff.mp ((Γ.mul_mem_cancel_right hg).mp k),
    fun hh => (Γ.mul_mem_cancel_left (Γ.inv_mem hh)).mp k⟩

/-- Theorem 20.7(1). Theorem 20.4's fiber criterion for membership
is precisely inclusion of the pointwise stabilizer. -/
theorem sufficient_iff_fixing (Γ : Subgroup G) (s : Set X) :
    Sufficient (observe (imageAt G X) s) (fun g => g ∈ Γ) ↔ fixingSubgroup G s ≤ Γ := by
  constructor
  · intro h g hg
    exact (iff_of_eq (h (observe_one_eq_iff.mpr hg))).mp Γ.one_mem
  · exact fun h _ _ e => propext (mem_iff_of_observe_eq h e)

/-- §20.4. Any single Boolean valid on the identity fiber forces the
stabilizer inclusion, even without a decoder on the other fibers. -/
theorem fixing_le_of_identity {Γ : Subgroup G} {s : Set X} {b : Bool}
    (h : ∀ g, observe (imageAt G X) s 1 = observe (imageAt G X) s g → membership Γ g b) :
    fixingSubgroup G s ≤ Γ :=
  fun g hg => (h g (observe_one_eq_iff.mpr hg)).mp ((h 1 rfl).mpr Γ.one_mem)

/-- §20.4. The criterion also gives the actual Boolean decoder on the image. -/
theorem selects_iff_fixing (Γ : Subgroup G) (s : Set X) :
    Selects (observe (imageAt G X) s) (membership Γ) ↔ fixingSubgroup G s ≤ Γ := by
  rw [selects_iff_common]
  constructor
  · intro h
    obtain ⟨_, hb⟩ := h 1
    exact fixing_le_of_identity hb
  · intro h g
    classical
    refine ⟨decide (g ∈ Γ), fun k e => ?_⟩
    exact decide_eq_true_eq.to_iff.trans (mem_iff_of_observe_eq h e)

/-- End of §20.4. Enlarging the observed set preserves sufficiency because
its pointwise stabilizer shrinks. -/
theorem sufficient_mono {Γ : Subgroup G} {s t : Set X}
    (hs : Sufficient (observe (imageAt G X) s) (fun g => g ∈ Γ)) (h : s ⊆ t) :
    Sufficient (observe (imageAt G X) t) (fun g => g ∈ Γ) :=
  (sufficient_iff_fixing Γ t).mpr ((fixingSubgroup_antitone G X h).trans
    ((sufficient_iff_fixing Γ s).mp hs))

/-- Theorem 20.7(2), lower bound. Every correct rule forces a sufficient
set on its identity run, with cardinality at most the number of calls. -/
theorem identity_run_bound {Γ : Subgroup G} {r : Rule (fun _ : X => X) Bool}
    (hc : Correct (imageAt G X) (membership Γ) r) {js : List X} {b : Bool}
    (e : Runs (imageAt G X) r 1 [] js b) :
    ∃ s : Finset X, fixingSubgroup G (s : Set X) ≤ Γ ∧ s.card ≤ js.length := by
  classical
  exact ⟨js.toFinset, fixing_le_of_identity (fun _ eq => hc.valid_of_observe_eq e eq),
    List.toFinset_card_le js⟩

/-- Theorem 20.7(2). This is the minimum over all correct deterministic
rules, including those with input-dependent stopping lengths. -/
theorem adaptiveCount_eq (Γ : Subgroup G) (X : Type v) [MulAction G X] :
    adaptiveCount (imageAt G X) (membership Γ) =
      minCount (fun s : Finset X => fixingSubgroup G (s : Set X) ≤ Γ) :=
  adaptiveCount_eq_minCount _ _ 1 _ (fun _ _ h => fixing_le_of_identity h)
    (fun s => (selects_iff_fixing Γ (s : Set X)).mpr)

/-- Theorem 20.7(2). The existence of any correct procedure is equivalent
to a finite sufficient set, including for infinite groups and spaces. -/
theorem exists_correct_iff_fixing (Γ : Subgroup G) (X : Type v) [MulAction G X] :
    (∃ r, Correct (imageAt G X) (membership Γ) r) ↔
      ∃ s : Finset X, fixingSubgroup G (s : Set X) ≤ Γ :=
  exists_correct_iff _ _ 1 _ (fun _ _ h => fixing_le_of_identity h)
    (fun s => (selects_iff_fixing Γ (s : Set X)).mpr)

/-- Theorem 20.7(2). Without a finite sufficient set the value is infinite
and even pointwise termination with correctness is impossible. -/
theorem no_finite_set (Γ : Subgroup G) (X : Type v) [MulAction G X]
    (h : ¬ ∃ s : Finset X, fixingSubgroup G (s : Set X) ≤ Γ) :
    adaptiveCount (imageAt G X) (membership Γ) = ⊤ ∧
      ¬ ∃ r, Correct (imageAt G X) (membership Γ) r :=
  ⟨(adaptiveCount_eq Γ X).trans (minCount_eq_top_iff.mpr h),
    mt (exists_correct_iff_fixing Γ X).mp h⟩

/-- Theorem 20.7(2), attainment. A minimal finite sufficient set gives
an optimal rule taking exactly its cardinality many steps at every input. -/
theorem exists_minimal_rule (Γ : Subgroup G) (X : Type v) [MulAction G X]
    (h : ∃ s : Finset X, fixingSubgroup G (s : Set X) ≤ Γ) :
    ∃ s : Finset X, ∃ r, fixingSubgroup G (s : Set X) ≤ Γ ∧
      (s.card : ℕ∞) = adaptiveCount (imageAt G X) (membership Γ) ∧
      Correct (imageAt G X) (membership Γ) r ∧
      ∀ g, ∃ b, Runs (imageAt G X) r g [] s.toList b := by
  obtain ⟨s, hs, he⟩ := exists_minCount h
  obtain ⟨r, hr⟩ := exists_rule_of_selects (s := s) ((selects_iff_fixing Γ (s : Set X)).mpr hs)
  refine ⟨s, r, hs, he.trans (adaptiveCount_eq Γ X).symm, ?_, ?_⟩
  · intro g
    obtain ⟨b, hb⟩ := hr g
    exact ⟨_, b, hb⟩
  · intro g
    obtain ⟨b, e, _⟩ := hr g
    exact ⟨b, e⟩

end SHIGURE.Query.Decision.Action
