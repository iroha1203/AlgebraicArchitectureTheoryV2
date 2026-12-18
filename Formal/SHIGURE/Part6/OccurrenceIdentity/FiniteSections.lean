import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteRefinement
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteRecords

/-! # Enumerating one-coordinate sections for Proposition 17.8

## Implementation notes

The finite input of Proposition 17.3 lists operations, occurrences and
records. Recursion on the argument list enumerates holes even if their
own sort is empty. Starting with complete tuples and deleting one entry
would lose precisely those sections. Domain decisions are computed by
lookup in positive domain records, using completeness from Setting 17.5.
-/

namespace SHIGURE.Occurrence.Enumeration

universe u

variable {σ : Signature.{u}} {A : Structure σ} {D : Complete A}
  (I : Enumeration D.system)

/-- All assignments of the fixed arguments, including the empty product. -/
def tuples : (Γ : List σ.SortType) → List (Assignment A.carrier Γ)
  | [] => [.empty]
  | s :: Γ => (I.values s).flatMap fun x => (tuples Γ).map (Assignment.cons x)

/-- Every typed assignment occurs in the finite Cartesian product. -/
theorem mem_tuples {Γ : List σ.SortType} (x : Assignment A.carrier Γ) :
    x ∈ I.tuples Γ := by
  induction Γ with
  | nil => exact List.mem_singleton.mpr x.eq_empty
  | cons s Γ ih =>
    rw [tuples]
    exact List.mem_flatMap.mpr ⟨x.head, I.mem_values s _,
      List.mem_map.mpr ⟨x.tail, ih _, x.cons_head_tail⟩⟩

variable [DecidableEq σ.SortType]

/-- Choose a hole of sort s, filling all other positions from the carriers. -/
def holes (s : σ.SortType) : (Γ : List σ.SortType) → List (Hole A.carrier Γ s)
  | [] => []
  | t :: Γ =>
    (if h : t = s then (I.tuples Γ).map (fun x => h.symm ▸ Hole.first (s := s) x)
     else []) ++ (I.values t).flatMap fun x => (holes s Γ).map (Hole.later x)

/-- Neither repeated sorts nor empty carriers require extra assumptions
for completeness of the one-coordinate enumeration. -/
theorem mem_holes {s : σ.SortType} {Γ : List σ.SortType} (k : Hole A.carrier Γ s) :
    k ∈ I.holes s Γ := by
  induction k with
  | first tail =>
    rw [holes, dif_pos rfl]
    exact List.mem_append_left _ (List.mem_map_of_mem (I.mem_tuples tail))
  | later x _ ih =>
    rw [holes]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨x, I.mem_values _ _, List.mem_map_of_mem ih⟩)

/-- Generate the complete section list used by the refinement step. -/
def sections (s : σ.SortType) : List (Σ e : Operation σ, Hole A.carrier e.arity.inputs s) :=
  I.operations.flatMap fun e => (I.holes s e.arity.inputs).map (Sigma.mk e)

/-- Coverage for the section input of Proposition 17.8 follows from
the finite data of Proposition 17.3. -/
theorem mem_sections (s : σ.SortType) (e : Operation σ)
    (k : Hole A.carrier e.arity.inputs s) : ⟨e, k⟩ ∈ I.sections s :=
  List.mem_flatMap.mpr ⟨e, I.mem_operations e, List.mem_map_of_mem (I.mem_holes k)⟩

variable [∀ s, DecidableEq (A.carrier s)]

/-- Tuple equality reduces to the occurrence tests of Proposition 17.3. -/
private def tupleEq (Γ : List σ.SortType) : DecidableEq (Assignment A.carrier Γ) :=
  fun x y => decidable_of_iff (∀ a ∈ coordinates (σ := σ) x y, a.2.1 = a.2.2) (by
    rw [coordinates_iff (fun a => a.2.1 = a.2.2)]
    exact ⟨fun h => Assignment.ext fun i => h i, by rintro rfl _ _; rfl⟩)

/-- Compute a domain decision for each operation from its complete records.
Total operations and quantities need no lookup. -/
def decideDomain (e : Operation σ) (x : Assignment A.carrier e.arity.inputs) :
    Decidable (A.applyOp e x).Dom := by
  cases e with
  | total _ | quantity _ => exact isTrue trivial
  | partialOp p =>
    letI : DecidableEq (Assignment A.carrier (σ.partialArity p).inputs) := tupleEq _
    exact decidable_of_iff (x ∈ I.rows true (.domain p))
      ((I.mem_rows true (.domain p) x).trans
        ⟨fun h => h.mp rfl, fun h => iff_of_true rfl h⟩)

/-- Relation truth readings also use positive records. This supplies the
decision needed by `Probe.ofTruth` for the relation leaves of Setting 17.5. -/
def decideRelation (r : σ.Rel) (x : Assignment A.carrier (σ.relInputs r)) :
    Decidable (x ∈ A.relation r) :=
  letI : DecidableEq (Assignment A.carrier (σ.relInputs r)) := tupleEq _
  decidable_of_iff (x ∈ I.rows true (.relation r))
    ((I.mem_rows true (.relation r) x).trans
      ⟨fun h => h.mp rfl, fun h => iff_of_true rfl h⟩)

/-- The finite records and the given list of evaluable basic readings
suffice to initialize the refinement procedure of Proposition 17.8. -/
def finiteReadings (basic : ∀ s, List (Probe D s))
    (domain : ∀ s p (h : Hole A.carrier (σ.partialArity p).inputs s),
      ∃ c ∈ basic s, c.view = ⟨_, fun x => truth.{u} (h.fill x ∈ A.partialDomain p)⟩)
    (relation : ∀ s r (h : Hole A.carrier (σ.relInputs r) s),
      ∃ c ∈ basic s, c.view = ⟨_, fun x => truth.{u} (h.fill x ∈ A.relation r)⟩)
    (quantity : ∀ s q (h : Hole A.carrier (σ.quantityArity q).inputs s),
      ∃ c ∈ basic s, c.view = ⟨_, fun x => Part.some (A.quantity q (h.fill x))⟩)
    (fixed : ∀ s, s ∈ D.fixed → ∃ c ∈ basic s, c.view = ⟨_, Part.some⟩)
    (extra : ∀ s Z f, D.extra s Z f → ∃ c ∈ basic s, c.view = ⟨Z, f⟩) :
    FiniteReadings D where
  basic := basic
  steps := I.sections
  mem_steps := I.mem_sections
  defined := I.decideDomain
  domain := domain
  relation := relation
  quantity := quantity
  fixed := fixed
  extra := extra

/-- Decide (17.2) from Proposition 17.3 enumerations and finite readings.
The occurrence bound uses the enumerations with duplicates removed. -/
def decideAgreement (R : FiniteReadings D) (s) (x y : A.carrier s) :
    Decidable ((D.vocabulary.agreement s).r x y) :=
  letI : Fintype σ.SortType := Fintype.ofList I.sorts I.mem_sorts
  letI : ∀ t, Fintype (A.carrier t) := fun t => Fintype.ofList (I.values t) (I.mem_values t)
  decidable_of_iff (R.separator? s x y = none) (R.separator?_eq_none_iff x y)

end SHIGURE.Occurrence.Enumeration
