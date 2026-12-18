import Formal.SHIGURE.Part6.ObservationRevision.InvalidationCone

/-! # Coordinate presentations and the revision seed (Setting 19.3)

## Implementation notes

A constraint includes its support. Replacing a test or its chosen
support can be represented by removal and insertion. Direct value
specifications use a separate optional field, since changing a value
only seeds its own coordinate. Additional inconsistent prescriptions
can always be represented by separate constraints.
-/

namespace SHIGURE.Observation.Revision

universe u v
variable {ι : Type u} {X : ι → Type v}

/-- One endpoint of a revision in product coordinates. -/
structure Endpoint (X : ι → Type v) where
  /-- Structural conditions, reference constraints and records. -/
  rules : Set (Constraint X)
  /-- A direct prescription, or no prescription, at each coordinate. -/
  specified : (i : ι) → Option (X i)

namespace Endpoint

variable (P Q : Endpoint X)

/-- The locality hypothesis of Setting 19.3, independent of the endpoint data. -/
def Local : Prop := ∀ c ∈ P.rules, DependsOn c.test c.support

/-- It suffices to compare assignments on each declared support. -/
theorem local_iff : P.Local ↔ ∀ c ∈ P.rules, DependsOn c.test c.support := Iff.rfl

/-- The coordinate vectors satisfying every constraint and specification. -/
def solutions : Set ((i : ι) → X i) :=
  {x | (∀ c ∈ P.rules, c.test x) ∧ ∀ i y, P.specified i = some y → x i = y}

/-- Unpack a solution at either endpoint. -/
theorem mem_solutions (x) : x ∈ P.solutions ↔
    (∀ c ∈ P.rules, c.test x) ∧ ∀ i y, P.specified i = some y → x i = y := Iff.rfl

/-- Supports in the union of the two rule sets. -/
def edges : Set (Set ι) := Constraint.support '' (P.rules ∪ Q.rules)

/-- The support of each rule on either side occurs in the hypergraph. -/
theorem support_mem {c} (h : c ∈ P.rules ∪ Q.rules) : c.support ∈ P.edges Q := ⟨_, h, rfl⟩

/-- The union of changed supports and directly changed coordinates. -/
def delta : Set ι :=
  {i | P.specified i ≠ Q.specified i ∨
    ∃ c, ¬ (c ∈ P.rules ↔ c ∈ Q.rules) ∧ i ∈ c.support}

/-- The two ways of seeding the cone in Setting 19.3. -/
theorem mem_delta (i) : i ∈ P.delta Q ↔ P.specified i ≠ Q.specified i ∨
    ∃ c, ¬ (c ∈ P.rules ↔ c ∈ Q.rules) ∧ i ∈ c.support := Iff.rfl

/-- The least region containing all changes and closed under both systems. -/
def region : Set ι := cone (P.edges Q) (P.delta Q)

/-- Membership of every change in the computed region. -/
theorem delta_subset : P.delta Q ⊆ P.region Q := subset_cone

/-- Either side of the revision has the separation property in Theorem 19.4. -/
theorem split {c} (h : c ∈ P.rules ∪ Q.rules) :
    c.support ⊆ P.region Q ∨ c.support ⊆ (P.region Q)ᶜ :=
  closed_iff.mp cone_closed _ (P.support_mem Q h)

/-- The cone is least even if compared to a region given by another method. -/
theorem region_least {U} (hd : P.delta Q ⊆ U) (hc : Closed (P.edges Q) U) :
    P.region Q ⊆ U := cone_least hd hc

/-- Every rule with at least one coordinate outside is common to both endpoints. -/
theorem common {c : Constraint X} {i} (hi : i ∈ c.support) (hout : i ∉ P.region Q) :
    c ∈ P.rules ↔ c ∈ Q.rules := by
  by_contra h
  exact hout (P.delta_subset Q (Or.inr ⟨c, h, hi⟩))

/-- The local specifications off the cone agree, including missing prescriptions. -/
theorem specified_eq {i} (hout : i ∉ P.region Q) : P.specified i = Q.specified i :=
  Classical.byContradiction fun h => hout (P.delta_subset Q (Or.inl h))

end Endpoint
end SHIGURE.Observation.Revision
