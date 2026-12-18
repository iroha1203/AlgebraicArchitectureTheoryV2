import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteRecords
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteSaturation

/-! # Compiling the inferences in Proposition 17.3

## Implementation notes

Each rule remembers its origin. For transitivity the intermediate occurrence
appears in the two premise pairs. For functionality the two entire source rows
are retained, even for operations of arity zero. Enumerating instances of the
five rules avoids recomputing an equivalence closure without its explanations.
-/

namespace SHIGURE.Occurrence

universe u
variable {σ : Signature.{u}} {E : σ.SortType → Type u}

/-- Labels distinguishing the five permitted inferences of §17.1. -/
inductive Origin {σ : Signature.{u}} (E : σ.SortType → Type u) where
  | request
  | refl
  | symm
  | trans
  | output (e : Operation σ) (x y : Assignment E (Table.graph e).context)

/-- A labelled inference concluding one typed pair. -/
abbrev Inference {σ : Signature.{u}} (E : σ.SortType → Type u) :=
  Rule (Pair (σ := σ) E) (Origin (σ := σ) E)

namespace Enumeration

variable {P : System (σ := σ) E} (I : Enumeration P)

/-- Instantiate the output rule on every pair in a positive graph. -/
def outputs (e : Operation σ) : List (Inference (σ := σ) E) :=
  let rows := I.rows true (.graph e)
  rows.flatMap fun x => rows.map fun y =>
    ⟨.output e x y, coordinates x.tail y.tail, ⟨e.arity.output, x.head, y.head⟩⟩

/-- Reflexivity, symmetry and transitivity at a fixed sort. -/
def equivalences (s : σ.SortType) : List (Inference (σ := σ) E) :=
  let xs := I.values s
  (xs.map fun x => ⟨.refl, [], ⟨s, x, x⟩⟩) ++
  (xs.flatMap fun x => xs.map fun y => ⟨.symm, [⟨s, x, y⟩], ⟨s, y, x⟩⟩) ++
  (xs.flatMap fun x => xs.flatMap fun y => xs.map fun z =>
    ⟨.trans, [⟨s, x, y⟩, ⟨s, y, z⟩], ⟨s, x, z⟩⟩)

/-- All ground instances of the five rules, with requests as leaves. -/
def rules : List (Inference (σ := σ) E) :=
  (I.requests.map fun a => ⟨.request, [], a⟩) ++
  I.sorts.flatMap I.equivalences ++ I.operations.flatMap I.outputs

/-- Translate closure under the three equivalence rules to mathlib's relation API. -/
theorem equivalences_iff (s : σ.SortType) (R : Pair (σ := σ) E → Prop) :
    (∀ r ∈ I.equivalences s, (∀ a ∈ r.premises, R a) → R r.conclusion) ↔
    Equivalence (fun x y => R ⟨s, x, y⟩) := by
  simp only [equivalences, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_flatMap, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, true_implies, and_true, I.mem_values]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, fun h => b _ _ h, fun h k => c _ _ _ ⟨h, k⟩⟩,
    fun h => ⟨⟨h.refl, fun _ _ => h.symm⟩, fun _ _ _ a => h.trans a.1 a.2⟩⟩

/-- Translate closure under the output rules back to equation (17.1). -/
theorem outputs_iff (θ : ∀ s, Setoid (E s)) :
    (∀ e ∈ I.operations, ∀ r ∈ I.outputs e,
      (∀ a ∈ r.premises, (θ a.1).r a.2.1 a.2.2) →
      (θ r.conclusion.1).r r.conclusion.2.1 r.conclusion.2.2) ↔ P.Functional θ := by
  simp only [outputs, List.forall_mem_flatMap, List.forall_mem_map, I.mem_rows,
    I.mem_operations, true_implies, coordinates_related]
  exact ⟨fun h e x y hx hy => h e x hx y hy, fun h e x hx y hy => h e x y hx hy⟩

/-- Any relation closed under the compiled rules is an equivalence in each sort. -/
theorem equivalence_of_closed (R : Pair (σ := σ) E → Prop)
    (h : ∀ r ∈ I.rules, (∀ a ∈ r.premises, R a) → R r.conclusion) (s) :
    Equivalence (fun x y => R ⟨s, x, y⟩) := by
  apply (I.equivalences_iff s R).mp
  intro r hr
  exact h r (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨s, I.mem_sorts s, hr⟩)))

/-- For setoids the ground rules impose precisely the requests and functionality. -/
theorem rules_iff (θ : ∀ s, Setoid (E s)) :
    (∀ r ∈ I.rules, (∀ a ∈ r.premises, (θ a.1).r a.2.1 a.2.2) →
      (θ r.conclusion.1).r r.conclusion.2.1 r.conclusion.2.2) ↔
    P.Extends θ ∧ P.Functional θ := by
  rw [rules, List.forall_mem_append, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_flatMap, List.forall_mem_flatMap, I.outputs_iff θ]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h s x y hxy
    exact h.1 ⟨s, x, y⟩ ((I.mem_requests s x y).mpr hxy) (by simp)
  · intro h
    constructor
    · rintro ⟨s, x, y⟩ ha _
      exact h s x y ((I.mem_requests s x y).mp ha)
    · intro s _
      exact (I.equivalences_iff s (fun a => (θ a.1).r a.2.1 a.2.2)).mpr (θ s).iseqv

end Enumeration
end SHIGURE.Occurrence
