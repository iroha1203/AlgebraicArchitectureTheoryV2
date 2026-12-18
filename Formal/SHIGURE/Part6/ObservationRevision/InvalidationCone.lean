import Mathlib.Data.Set.Lattice

/-! # Semantic invalidation by support closure (Setting 19.3)

## Implementation notes

The closure calculation uses only the support hypergraph. It is
independent of the cardinalities of the coordinate domains and of
satisfiability. The support of a constraint need not be minimal.
Changed value specifications are handled separately in the seed.
-/

namespace SHIGURE.Observation.Revision

universe u v w
variable {ι : Type u} {X : ι → Type v} {Z : Type w}

/-- A function on the coordinate product factors through agreement on S. -/
def Depends (S : Set ι) (f : ((i : ι) → X i) → Z) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

/-- The same condition stated using the projection to S. -/
theorem depends_iff (S : Set ι) (f : ((i : ι) → X i) → Z) :
    Depends S f ↔ ∀ x y, S.restrict x = S.restrict y → f x = f y :=
  ⟨fun h x y he => h x y (fun i hi => congrFun he ⟨i, hi⟩),
    fun h x y he => h x y (funext fun i => he i i.property)⟩

/-- One constraint, including the support supplied with it in Setting 19.3. -/
structure Constraint (X : ι → Type v) where
  /-- All coordinates that may be read. -/
  support : Set ι
  /-- Truth on the entire product. -/
  test : ((i : ι) → X i) → Prop
  /-- Sufficient information for the test. -/
  depends : Depends support test

/-- Closure under every support meeting the region, as in (19.2). -/
def Closed (edges : Set (Set ι)) (C : Set ι) : Prop :=
  ∀ S ∈ edges, (S ∩ C).Nonempty → S ⊆ C

variable {edges : Set (Set ι)} {C Δ : Set ι}

/-- The inside and outside alternatives for a constraint. -/
theorem closed_iff : Closed edges C ↔ ∀ S ∈ edges, S ⊆ C ∨ S ⊆ Cᶜ := by
  constructor
  · intro h S hs
    by_cases hi : (S ∩ C).Nonempty
    · exact Or.inl (h S hs hi)
    · exact Or.inr fun i hsi hci => hi ⟨i, hsi, hci⟩
  · rintro h S hs ⟨i, hi, hc⟩
    exact (h S hs).resolve_right fun out => out hi hc

/-- Arbitrary intersections retain (19.2). -/
theorem closed_sInter {T : Set (Set ι)} (h : ∀ U ∈ T, Closed edges U) :
    Closed edges (⋂₀ T) := by
  rintro S hs ⟨i, hi, hit⟩ j hj
  exact Set.mem_sInter.mpr fun U hu =>
    h U hu S hs ⟨i, hi, Set.mem_sInter.mp hit U hu⟩ hj

/-- The semantic invalidation cone of Setting 19.3. -/
def cone (edges : Set (Set ι)) (Δ : Set ι) : Set ι :=
  ⋂₀ {U | Δ ⊆ U ∧ Closed edges U}

/-- All changed coordinates are included at the start. -/
theorem subset_cone : Δ ⊆ cone edges Δ :=
  fun _ hi => Set.mem_sInter.mpr fun _ h => h.1 hi

/-- The cone is closed under all supports used by either endpoint. -/
theorem cone_closed : Closed edges (cone edges Δ) :=
  closed_sInter fun _ h => h.2

/-- Minimality among all closed supersets of the seed. -/
theorem cone_least (hd : Δ ⊆ C) (hc : Closed edges C) : cone edges Δ ⊆ C :=
  Set.sInter_subset_of_mem ⟨hd, hc⟩

end SHIGURE.Observation.Revision
