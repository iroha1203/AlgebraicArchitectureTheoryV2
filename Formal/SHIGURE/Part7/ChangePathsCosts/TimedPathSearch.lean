import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathTables

/-! # The optimal named full path groupoid of Theorem E.6

## Implementation notes

The semantic family is specified before the search. Each time has a state from
the named collection. The actual incident and fixed isomorphisms must have an
allowed theory comparison. The independent semantic admissibility test can inspect
intermediate times and evaluation results. Its terminating primitive reader is a
scan as in Theorem 23.2. The one-bag decomposition includes all these variables.
The general tree decomposition has the same result by `optimize_eq_oneBag`.

The computations produce tables. The proofs identify the images of these tables
inside the fixed path groupoid, including all its morphisms between retained
objects. An object outside the prescribed carriers is never required to occur.
-/

namespace SHIGURE.TimedPaths

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges
  SHIGURE.Observation SHIGURE.FiniteDetermination.Search SHIGURE.TreeOptimization

universe c ch w wh e eh j q

variable {W : Type w} [Groupoid.{wh} W] {E : Type e} [Groupoid.{eh} E]
    {J : Type j} {Q : Type q} {S T : E ⥤ W} {n : ℕ}
    {C : Type c} [Category.{ch} C]

namespace PathTable

variable {pos : J → Fin (n + 1)} {fixed : J → W}

/-- The rational objective sums the local step fees, once for each occurrence in time. -/
def cost [Fintype Q] (c : Q → E → ℚ≥0) (x : PathTable S T n pos fixed) : ℚ≥0 :=
  ∑ i, ∑ q, c q (x.step i)

/-- Evaluate the cost by time and then by the components of each chosen step fee. -/
theorem cost_eq_sum [Fintype Q] (c : Q → E → ℚ≥0) (x : PathTable S T n pos fixed) :
    cost c x = ∑ i, ∑ q, c q (x.step i) := rfl

/-- Exhaust all primitive tuples and run the finite optimization at this length.
No equality on an entire state, path or witnessed rule is needed. -/
def search [DecidableEq J] [Fintype Q]
    (pins : Enumeration J) (states : Enumeration W) (rules : Enumeration E)
    (arrows : ∀ u v : W, Enumeration (u ⟶ v)) {P : PathTable S T n pos fixed → Prop}
    (s : Scan P) (c : Q → E → ℚ≥0) : Value × List (PathTable S T n pos fixed) :=
  solveScan (enumerate S T n pos fixed pins states rules arrows) s (cost c)

end PathTable

namespace Reading

variable (R : Reading S T C) (pos : J → Fin (n + 1)) (fixed : J → W)

/-- The actual ambient comparison groupoid, before restricting named objects. -/
abbrev Paths := GeneralFixedPath R.steps n pos (fun k => (R.states.obj (fixed k)).of)

variable (allowed : ∀ u v : W, (R.states.obj u ⟶ R.states.obj v) → Prop)
    (legal : R.Paths pos fixed → Prop)

/-- The named semantic family in §8.4, given by allowed states and actual isomorphisms,
the witnessed rules and the fixed tests. The equations compare every incidence with
the primitive endpoint identification of the corresponding semantic rule. -/
def family : ObjectProperty (R.Paths pos fixed) := fun z =>
  legal z ∧ ∃ v : Fin (n + 1) → W,
    ∃ a : ∀ i : Fin n, R.states.obj (v i.castSucc) ⟶ R.states.obj (S.obj (z.fst.edge i)),
    ∃ b : ∀ i : Fin n, R.states.obj (T.obj (z.fst.edge i)) ⟶ R.states.obj (v i.succ),
    ∃ d : ∀ k, R.states.obj (v (pos k)) ⟶ R.states.obj (fixed k),
      (∀ i, allowed (v i.castSucc) (S.obj (z.fst.edge i)) (a i)) ∧
      (∀ i, allowed (T.obj (z.fst.edge i)) (v i.succ) (b i)) ∧
      (∀ k, allowed (v (pos k)) (fixed k) (d k)) ∧
      read z =
        ⟨fun i => (R.states.obj (v i)).of, z.fst.edge,
          fun i => (a i ≫ R.src.hom.app (z.fst.edge i)).iso,
          fun i => (R.tgt.inv.app (z.fst.edge i) ≫ b i).iso, fun k => (d k).iso⟩

/-- The same realized path passes when its identifications are allowed and fails when
the fixed comparison at the supplied position is excluded. -/
theorem family_accept_reject (x : PathTable S T n pos fixed) (k : J) :
    R.family pos fixed (fun _ _ _ => True) (fun _ => True) (R.path x) ∧
      ¬ R.family pos fixed (fun _ _ _ => False) (fun _ => True) (R.path x) := by
  constructor
  · exact ⟨trivial, x.vertex, fun i => R.states.map (x.src i),
      fun i => R.states.map (x.tgt i), fun j => R.states.map (x.pin j),
      fun _ => trivial, fun _ => trivial, fun _ => trivial, rfl⟩
  · rintro ⟨_, _, _, _, _, _, _, h, _⟩
    exact h k

variable (complete : ∀ u v f, allowed u v f ↔ ∃ g : u ⟶ v, R.states.map g = f)

include complete

/-- Theorem E.6, exact coverage of the independently specified named family.
All witnesses of allowed incidence and fixed maps are recovered componentwise. -/
theorem family_iff (z : R.Paths pos fixed) :
    R.family pos fixed allowed legal z ↔
      ∃ x : PathTable S T n pos fixed, legal (R.path x) ∧ R.path x = z := by
  constructor
  · rintro ⟨hz, v, a, b, d, ha, hb, hd, he⟩
    obtain ⟨src, hs⟩ := Classical.skolem.mp fun i => (complete _ _ _).mp (ha i)
    obtain ⟨tgt, ht⟩ := Classical.skolem.mp fun i => (complete _ _ _).mp (hb i)
    obtain ⟨pin, hp⟩ := Classical.skolem.mp fun k => (complete _ _ _).mp (hd k)
    let x : PathTable S T n pos fixed := ⟨v, z.fst.edge, src, tgt, pin⟩
    have hx : R.path x = z := by
      apply (rowsEquiv R.steps n pos (fun k => (R.states.obj (fixed k)).of)).symm.injective
      change read (R.path x) = read z
      rw [read_path, he]
      simp only [x, hs, ht, hp]
    exact ⟨x, hx.symm ▸ hz, hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x.vertex, fun i => R.states.map (x.src i), fun i => R.states.map (x.tgt i),
      fun k => R.states.map (x.pin k), fun i => (complete _ _ _).mpr ⟨x.src i, rfl⟩,
      fun i => (complete _ _ _).mpr ⟨x.tgt i, rfl⟩,
      fun k => (complete _ _ _).mpr ⟨x.pin k, rfl⟩, rfl⟩

/-- The semantic objective uses exactly the original witnessed rules. -/
def cost [Fintype Q] (c : Q → E → ℚ≥0) (z : R.Paths pos fixed) : ℚ≥0 :=
  ∑ i, ∑ q, c q (z.fst.edge i)

variable [Fintype Q] (c : Q → E → ℚ≥0)

omit complete in
/-- Every component cost invariant under the original rule comparisons gives a
comparison-invariant total, without any condition on the length. -/
theorem cost_eq (hc : ∀ q u v, (u ⟶ v) → c q u = c q v)
    {x y : R.Paths pos fixed} (f : x ⟶ y) :
    R.cost pos fixed c x = R.cost pos fixed c y :=
  Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun q _ => hc q _ _ (f.fst.edge i)

/-- The true full subcategory of the ambient path groupoid on named minimizers.
Its morphisms, identities, inverses and composition come from that groupoid. -/
abbrev Optimal := ObjectProperty.FullSubcategory (fun z : R.Paths pos fixed =>
  R.family pos fixed allowed legal z ∧
    ∀ z', R.family pos fixed allowed legal z' → R.cost pos fixed c z ≤ R.cost pos fixed c z')

omit complete in
/-- Isomorphism closure within the specified finite family, with the invariance
hypothesis on the individual step fees. -/
theorem optimal_closed (hc : ∀ q u v, (u ⟶ v) → c q u = c q v)
    (x : R.Optimal pos fixed allowed legal c) {y : R.Paths pos fixed}
    (hy : R.family pos fixed allowed legal y) (f : x.obj ≅ y) :
    R.family pos fixed allowed legal y ∧
      ∀ z, R.family pos fixed allowed legal z → R.cost pos fixed c y ≤ R.cost pos fixed c z := by
  refine ⟨hy, ?_⟩
  rw [← R.cost_eq pos fixed c hc f.hom]
  exact x.property.2

variable [DecidableEq J] (pins : Enumeration J) (states : Enumeration W)
    (rules : Enumeration E) (arrows : ∀ u v : W, Enumeration (u ⟶ v))
    (s : Scan (fun x : PathTable S T n pos fixed => legal (R.path x)))

/-- The computed value is infinite precisely when the named path groupoid is empty. -/
theorem search_eq_top_iff :
    (PathTable.search pins states rules arrows s c).1 = ⊤ ↔
      ¬ ∃ z, R.family pos fixed allowed legal z := by
  rw [PathTable.search, solveScan_eq_top_iff]
  apply not_congr
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (R.family_iff pos fixed allowed legal complete _).mpr ⟨x, hx, rfl⟩⟩
  · rintro ⟨z, hz⟩
    obtain ⟨x, hx, _⟩ := (R.family_iff pos fixed allowed legal complete z).mp hz
    exact ⟨x, hx⟩

/-- Exact cost readback at each retained object, with the empty case included. -/
theorem mem_search_iff_value (z : R.Paths pos fixed) :
    z ∈ (PathTable.search pins states rules arrows s c).2.map R.path ↔
      R.family pos fixed allowed legal z ∧
      (R.cost pos fixed c z : Value) = (PathTable.search pins states rules arrows s c).1 := by
  rw [List.mem_map, PathTable.search, R.family_iff pos fixed allowed legal complete]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hp, he⟩ := (mem_solveScan_iff _ _ _ x).mp hx
    exact ⟨⟨x, hp, rfl⟩, he⟩
  · rintro ⟨⟨x, hx, rfl⟩, he⟩
    exact ⟨x, (mem_solveScan_iff _ _ _ x).mpr ⟨hx, he⟩, rfl⟩

/-- Theorem E.6, recovery of all and only the objects of the optimal full subcategory. -/
theorem mem_search_iff (z : R.Paths pos fixed) :
    z ∈ (PathTable.search pins states rules arrows s c).2.map R.path ↔
      R.family pos fixed allowed legal z ∧
      ∀ y, R.family pos fixed allowed legal y → R.cost pos fixed c z ≤ R.cost pos fixed c y := by
  rw [List.mem_map, PathTable.search, R.family_iff pos fixed allowed legal complete]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hp, he⟩ := (mem_solveScan_iff_minimal _ _ _ x).mp hx
    refine ⟨⟨x, hp, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨w, hw, rfl⟩ := (R.family_iff pos fixed allowed legal complete y).mp hy
    exact he w hw
  · rintro ⟨⟨x, hx, rfl⟩, he⟩
    refine ⟨x, (mem_solveScan_iff_minimal _ _ _ x).mpr ⟨hx, ?_⟩, rfl⟩
    intro y hy
    exact he (R.path y) ((R.family_iff pos fixed allowed legal complete _).mpr ⟨y, hy, rfl⟩)

/-- Theorem E.6, fullness for every pair of optimal objects. The two equalities of
objects only transport the domain and codomain of the original arrow. -/
theorem recover_full (h₀ : ∃ k, pos k = 0)
    (same : ∀ {u v : W}, (u ⟶ v) → (u ⟶ v) → Bool)
    (ok : ∀ {u v : W} (f g : u ⟶ v), same f g = true ↔ R.states.map f = R.states.map g)
    (steps : ∀ u v : E, Enumeration (u ⟶ v))
    (x y : R.Optimal pos fixed allowed legal c) :
    let out := (PathTable.search pins states rules arrows s c).2
    ∃ u ∈ out, ∃ v ∈ out, ∃ hu : R.path u = x.obj, ∃ hv : R.path v = y.obj,
      ∀ f : x ⟶ y, ∃ a, ∃ ha : a ∈ comparisons u v pins same arrows steps,
        R.comparison u v pins same ok arrows steps a ha =
          eqToHom hu ≫ f.hom ≫ eqToHom hv.symm := by
  have h := R.mem_search_iff pos fixed allowed legal complete c pins states rules arrows s
  obtain ⟨u, hu, eu⟩ := List.mem_map.mp ((h x.obj).mpr x.property)
  obtain ⟨v, hv, ev⟩ := List.mem_map.mp ((h y.obj).mpr y.property)
  exact ⟨u, hu, v, hv, eu, ev, fun f =>
    R.comparisons_complete u v pins same ok h₀ arrows steps
      (eqToHom eu ≫ f.hom ≫ eqToHom ev.symm)⟩

end Reading

end SHIGURE.TimedPaths
