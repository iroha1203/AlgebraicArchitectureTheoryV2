import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathCandidates
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationRunExamples

/-! # Two change times with equal minimum cost in Theorem E.6

## Implementation notes

Use the singleton carrier, unary relation and partial operation from
Theorem 23.2. A change may turn the relation on. Pin the initial world
with the relation off and the final world with it on. In both worlds
the partial operation is nowhere defined. The two instants at which the
relation could change must not be identified, even though the carrier
is fixed and the charge for changing the relation is the same.

Use the actual enumeration of primitive changes, including the two
incident isomorphisms at the middle time. A second fee on the source
breaks the tie. Characterizing membership for every candidate avoids
assuming either the number of solutions or a preferred execution order.
-/

namespace SHIGURE.TimedPaths.Clock

open CategoryTheory SHIGURE.Observation
  SHIGURE.FiniteDetermination.Search SHIGURE.FiniteDetermination.Search.Labeling
  SHIGURE.FiniteDetermination.Search.Executions SHIGURE.FiniteDetermination.Search.Presentation
  SHIGURE.FiniteDetermination.Search.Examples.OnePoint

/-- The single theory or witness name admits just the identity comparison. -/
def unitCatalogue : Catalogue (Discrete Unit) where
  types := ⟨[⟨()⟩],fun x => by rcases x with ⟨⟨⟩⟩; exact .head _⟩
  typeEq := fun x y => isTrue (Subsingleton.elim x y)
  comparisons x y :=
    ⟨[eqToHom (Subsingleton.elim x y)], fun _ => List.mem_singleton.mpr (Subsingleton.elim _ _)⟩
  equal _ _ f g := isTrue (Subsingleton.elim f g)

/-- All changes passing the original scan are eligible. The sole extra witness
has no additional structure. -/
def tests : Restrictions step.Solution (Discrete Unit) where
  objects := ⟨Procedure.free _,Procedure.free _⟩
  compare _ _ := ⟨Procedure.free _,Procedure.free _,Procedure.free _⟩
  refl _ := ⟨True.intro,True.intro,True.intro⟩
  trans _ _ _ _ _ _ _ := ⟨True.intro,True.intro,True.intro⟩
  symm _ _ _ _ := ⟨True.intro,True.intro,True.intro⟩

/-- All interpreted theory comparisons are the identity on the same theory. -/
def theoryEquality : TheoryEquality (labels single) :=
  ⟨fun _ _ => true,fun _ _ _ _ => iff_of_true rfl rfl⟩

/-- The two external observations prescribe relation bits and an empty domain. -/
def endpoints (a b : Bool) (j : Bool) : (labels single).Node :=
  ⟨⟨()⟩,world single (if j then b else a) false ()⟩

/-- The two pin labels remain distinct even if the clock has length zero. -/
def pos (n : ℕ) (j : Bool) : Fin (n+1) := if j then Fin.last n else 0

/-- Exhaust both pin labels for the path and comparison tests. -/
def pins : Enumeration Bool := ⟨[false,true],fun i => by cases i <;> simp⟩

/-- Read the unary relation at the unique state of a world. -/
def bit (x : (labels single).Node) : Bool :=
  x.value.val.relation () (Assignment.cons () Assignment.empty)

/-- A change costs one half. The optional second charge is one third at
any step whose source already satisfies the relation. -/
def fees (surcharge : Bool) (j : Bool) (r : tests.Record) : ℚ≥0 :=
  let a := bit r.data.1.source
  let b := bit r.data.1.target
  if j then (if surcharge && a then 1/3 else 0) else if a != b then 1/2 else 0

/-- An incidence comparison preserves the relation bit in both directions. -/
theorem bit_eq {x y : (labels single).Node} (f : x ⟶ y) : bit x = bit y := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    exact f.2.property.1.relation () (Assignment.cons () Assignment.empty) h
  · intro h
    exact f.2.property.2.1.relation () (Assignment.cons () Assignment.empty) h

/-- Each individual rational fee is invariant under witnessed comparisons. -/
theorem fees_invariant (surcharge j : Bool) (x y : tests.Record) (f : x ⟶ y) :
    fees surcharge j x = fees surcharge j y := by
  have hs : bit x.data.1.source = bit y.data.1.source := bit_eq ((Native.src step tests).map f)
  have ht : bit x.data.1.target = bit y.data.1.target := bit_eq ((Native.tgt step tests).map f)
  simp only [fees,hs,ht]

/-- The world used at a given time, with the partial operation undefined. -/
def node (b : Bool) : (labels single).Node := ⟨⟨()⟩,world single b false ()⟩

/-- A monotone change of the relation bit passes the directed primitive scan. -/
def event (a b : Bool) (h : a = true → b = true) : tests.Record :=
  let r : step.Raw := ⟨⟨()⟩,(node a).value.val,(node b).value.val,fun _ _ => ()⟩
  have ok : step.valid r := (step.scan.correct r).mp (by
    cases a <;> cases b <;> first | rfl | exact (Bool.false_ne_true (h rfl)).elim)
  ⟨(⟨r,ok⟩,⟨()⟩), True.intro,True.intro⟩

/-- The actual two-step table with both prescribed endpoint worlds. -/
abbrev Timed := Native.Tables step tests (pos 2) (endpoints false true)

/-- With the middle bit off the change is late. With it on the change is early. -/
def walk (b : Bool) : Timed where
  vertex i := node (if i = 0 then false else if i = 1 then b else true)
  step i := if i = 0 then event false b (fun h => (Bool.false_ne_true h).elim)
    else event b true (fun _ => rfl)
  src i := by
    cases i using Fin.cases with
    | zero => exact 𝟙 _
    | succ j => rw [Subsingleton.elim j 0]; exact 𝟙 _
  tgt i := by
    cases i using Fin.cases with
    | zero => exact 𝟙 _
    | succ j => rw [Subsingleton.elim j 0]; exact 𝟙 _
  pin k := by cases k <;> exact 𝟙 _

/-- Even before testing naturality there is no comparison at the middle vertex. -/
theorem no_middle_comparison (a : Parts (walk false) (walk true)) : False :=
  Bool.false_ne_true (bit_eq (a.1 1))

/-- Both endpoint identifications and both incidences constrain the local bits. -/
theorem ends (x : Timed) :
    bit (x.step 0).data.1.source = false ∧
    bit (x.step 0).data.1.target = bit (x.step 1).data.1.source ∧
    bit (x.step 1).data.1.target = true := by
  exact ⟨(bit_eq (x.src 0)).symm.trans (bit_eq (x.pin false)),
    (bit_eq (x.tgt 0)).trans (bit_eq (x.src 1)), (bit_eq (x.tgt 1)).trans (bit_eq (x.pin true))⟩

/-- The first charge occurs exactly once. Only the intermediate state
can contribute the second charge. -/
theorem two_step_cost (f : Bool) (x : Timed) :
    PathTable.cost (fees f) x = 1/2 + (if f && bit (x.vertex 1) then 1/3 else 0) := by
  obtain ⟨h0,h01,h2⟩ := ends x
  have h1' : bit (x.step 1).data.1.source = bit (x.vertex 1) := (bit_eq (x.src 1)).symm
  have h1 := h01.trans h1'
  rw [PathTable.cost_eq_sum, Fin.sum_univ_two]
  simp only [Fintype.sum_bool, fees,h0,h2,h1,h1']
  cases f <;> cases bit (x.vertex 1) <;> simp [add_comm]

/-- No additional path condition is imposed after the primitive tests and pins. -/
def accept : Scan (fun _ : Timed => True) :=
  ⟨fun _ => [],fun _ => iff_of_true rfl True.intro⟩

/-- Search the full finite catalogue with the indicated second charge. -/
def best (f : Bool) :=
  Native.optimize step tests unitCatalogue unitCatalogue unitCatalogue
    (pos 2) (endpoints false true) pins (fees f) accept

/-- The algorithm returns a path exactly when its middle state adds no surcharge. -/
theorem winner_iff (f : Bool) (x : Timed) :
    x ∈ (best f).2 ↔ (f && bit (x.vertex 1)) = false := by
  let e := PathTable.enumerate (Native.src step tests) (Native.tgt step tests) 2
    (pos 2) (endpoints false true) pins (Node.enumerate (labels single) unitCatalogue)
    (Native.rules step tests unitCatalogue unitCatalogue) (Node.arrows unitCatalogue)
  change x ∈ (TreeOptimization.solveScan e accept (PathTable.cost (fees f))).2 ↔ _
  rw [TreeOptimization.mem_solveScan_iff_minimal, true_and]
  constructor
  · intro h
    have hy := h (walk false) True.intro
    rw [two_step_cost,two_step_cost] at hy
    change 1/2 + (if f && bit (x.vertex 1) then 1/3 else 0) ≤
      (1/2 : ℚ≥0) + (if f && false then 1/3 else 0) at hy
    cases hc : f && bit (x.vertex 1)
    · rfl
    · simp [hc] at hy
  · intro h y _
    rw [two_step_cost,two_step_cost,h]
    simp

/-- The two change times tie without the second fee. Enabling it removes
only the earlier one of the two. -/
theorem both_times :
    walk false ∈ (best false).2 ∧ walk true ∈ (best false).2 ∧
    walk false ∈ (best true).2 ∧ walk true ∉ (best true).2 :=
  ⟨(winner_iff _ _).mpr rfl,(winner_iff _ _).mpr rfl,
    (winner_iff _ _).mpr rfl,fun h => Bool.false_ne_true ((winner_iff _ _).mp h).symm⟩

/-- The computed minimum stays at one half even when the tie is broken. -/
theorem minimum (f : Bool) : (best f).1 = ↑(1/2 : ℚ≥0) := by
  let e := PathTable.enumerate (Native.src step tests) (Native.tgt step tests) 2
    (pos 2) (endpoints false true) pins (Node.enumerate (labels single) unitCatalogue)
    (Native.rules step tests unitCatalogue unitCatalogue) (Node.arrows unitCatalogue)
  have h := ((TreeOptimization.mem_solveScan_iff e accept (PathTable.cost (fees f))
    (walk false)).mp ((winner_iff f _).mpr (by cases f <;> rfl))).2
  rw [two_step_cost] at h
  have hn : bit ((walk false).vertex 1) = false := rfl
  rw [hn, Bool.and_false] at h
  simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using h.symm

/-- The two winners of equal cost have no morphism in the actual iterated
fixed path groupoid of Chapter 8. -/
theorem no_comparison :
    IsEmpty ((Native.reading step tests).path (walk false) ⟶
      (Native.reading step tests).path (walk true)) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨g,_⟩ := (Native.reading step tests).cover_hom (walk false) (walk true)
    ⟨false,rfl⟩ f
  exact no_middle_comparison g

/-- The comparison search retains each of the two identity rows. -/
theorem identity_listed (b : Bool) :
    identities (walk b) ∈ Native.arrows step tests unitCatalogue unitCatalogue unitCatalogue
      theoryEquality (pos 2) (endpoints false true) pins (walk b) (walk b) := by
  obtain ⟨h,_⟩ := (Native.reading step tests).identities_retained (walk b) pins
    (Native.same theoryEquality) (Native.same_iff theoryEquality) (Node.arrows unitCatalogue)
    (Native.ruleArrows step tests unitCatalogue unitCatalogue unitCatalogue)
  exact h

end SHIGURE.TimedPaths.Clock
