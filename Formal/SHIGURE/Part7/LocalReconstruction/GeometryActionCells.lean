import Formal.SHIGURE.Part7.LocalReconstruction.GeometryFiberActions

/-! # Graph tests for arbitrary context actions (Example 22.2b)

## Implementation notes

At a fixed input triple every pair of target names has its own answers,
even if neither name occurs in the forward graph. The test uses only the
names and the forward point values. The converse uses the inverse graphs
to prove that the tested answers determine the entire conjugate action.
For observables the first name of the block is the second context.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

variable {C D : Type u} {U : RealTypes C} {V : RealTypes D}

/-- At one query, all candidate input and output names and values. -/
abbrev ActionBlock {D : Type u} (X : D → Type u) :=
  ∀ k l, X k → X l → Prop

namespace ActionBlock

variable {X : D → Type u} {i j : D} {P Q : Type u}

/-- Retain only the named pair and compare the actual value at that pair. -/
def graph (h : X i → X j) : ActionBlock X :=
  fun k l y z => ∃ e : i = k, ∃ d : j = l, d ▸ h (e.symm ▸ y) = z

/-- A successful query determines both names. -/
theorem names {h : X i → X j} {k l : D} {y : X k} {z : X l} (p : graph h k l y z) :
    i = k ∧ j = l := by
  obtain ⟨e, d, _⟩ := p
  exact ⟨e, d⟩

/-- At the chosen names the bit tests equality with the actual value. -/
theorem graph_iff (h : X i → X j) (y : X i) (z : X j) :
    graph h i j y z ↔ h y = z :=
  ⟨fun ⟨_, _, p⟩ => p, fun p => ⟨rfl, rfl, p⟩⟩

/-- All pairs outside the forward graph must be empty. Inside the graph,
the output bit is the forward image of the result on the original carrier. -/
structure Fits (b : ActionBlock X) (e : P ≃ X i) (d : Q ≃ X j) (g : P → Q) : Prop where
  /-- Eliminate answers with either name wrong. -/
  names : ∀ k l y z, b k l y z → i = k ∧ j = l
  /-- Test every result, including every negative bit. -/
  value : ∀ x z, b i j (e x) z ↔ d (g x) = z

/-- A commuting square specifies the whole block, without a preimage
requirement on the context names. -/
theorem fits_iff (b : ActionBlock X) (e : P ≃ X i) (d : Q ≃ X j) (g : P → Q)
    (h : X i → X j) (p : ∀ x, h (e x) = d (g x)) : Fits b e d g ↔ b = graph h := by
  constructor
  · intro t
    funext k l y z
    apply propext
    constructor
    · intro q
      obtain ⟨rfl, rfl⟩ := t.names k l y z q
      obtain ⟨x, rfl⟩ := e.surjective y
      exact (graph_iff h _ _).2 ((p x).trans ((t.value x z).1 q))
    · intro q
      obtain ⟨rfl, rfl⟩ := names q
      obtain ⟨x, rfl⟩ := e.surjective y
      exact (t.value x z).2 ((p x).symm.trans ((graph_iff h _ _).1 q))
  · rintro rfl
    refine ⟨fun _ _ _ _ => names, fun x z => ?_⟩
    rw [graph_iff, p]

/-- The independent answers on pairs, before any validity test is imposed. -/
def rows (X : D → Type u) : Rows (ActionBlock X) :=
  (Rows.family fun k => Rows.family fun l => Rows.entries fun _ : X k × X l => Prop).pack
    { toFun := fun b k l y z => b k l (y, z)
      invFun := fun b k l p => b k l p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Reading a block at a pair means querying its original finite table. -/
theorem slot (b : (rows X).Data) (k l : D) (y : X k) (z : X l) :
    (b k l).value (y, z) ↔ (rows X).assemble b k l y z := Iff.rfl

end ActionBlock

/-- The three independent blocks for one triple. -/
@[ext]
structure ActionCells {D : Type u} (V : RealTypes D) where
  /-- Action on supports. -/
  support : ActionBlock V.Support
  /-- Action on axes. -/
  axis : ActionBlock V.Axis
  /-- Action on observables, queried from the second context to the first. -/
  observable : ActionBlock V.Observable

namespace ActionCells

variable {i j : C} {f : C → D}

/-- The primitive active and inactive tests for all three sorts. -/
structure Valid (b : ActionCells V) (a : RealMap .explicit f U V)
    (g : FiberArrow U i j) : Prop where
  /-- The first support equivalence supplies the inputs. -/
  support : ActionBlock.Fits b.support (a.support i) (a.support j) g.support
  /-- The first axis equivalence supplies the inputs. -/
  axis : ActionBlock.Fits b.axis (a.axis i) (a.axis j) g.axis
  /-- The second observable equivalence supplies the inputs. -/
  observable : ActionBlock.Fits b.observable (a.observable j) (a.observable i) g.observable

/-- Record all answers of a single triple, even when it is not a restriction. -/
def read {k l : D} (h : FiberArrow V k l) : ActionCells V :=
  ⟨ActionBlock.graph h.support, ActionBlock.graph h.axis, ActionBlock.graph h.observable⟩

/-- The tests reconstruct precisely the conjugate triple, with its two names. -/
theorem valid_iff (b : ActionCells V) (a : RealMap .explicit f U V) (g : FiberArrow U i j) :
    b.Valid a g ↔ b = read (a.transport g) := by
  have hs := ActionBlock.fits_iff b.support (a.support i) (a.support j) g.support
    (a.transport g).support (a.transport_support g)
  have ha := ActionBlock.fits_iff b.axis (a.axis i) (a.axis j) g.axis
    (a.transport g).axis (a.transport_axis g)
  have ho := ActionBlock.fits_iff b.observable (a.observable j) (a.observable i) g.observable
    (a.transport g).observable (a.transport_observable g)
  exact ⟨fun p => ActionCells.ext (hs.1 p.support) (ha.1 p.axis) (ho.1 p.observable),
    by
      rintro rfl
      exact ⟨hs.2 rfl, ha.2 rfl, ho.2 rfl⟩⟩

/-- Three families of finite tables and no native action field. -/
def rows (V : RealTypes D) : Rows (ActionCells V) :=
  ((ActionBlock.rows V.Support).pair
    ((ActionBlock.rows V.Axis).pair (ActionBlock.rows V.Observable))).pack
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun b => (b.support, b.axis, b.observable)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end ActionCells

end SHIGURE.Reconstruction.Geometry
