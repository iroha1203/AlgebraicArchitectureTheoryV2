import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRecords

/-! # Complete chart records and failures of the point tests (Example 22.2b)

## Implementation notes

The selected source and the structure objects each have two points.
The unique context has two distinct endomorphisms. Its specified cover
has actual pair and triple overlaps, and the root represents the matching
families. The chart has a variable, dependent local data and a genuine
polynomial relation. Varying the coefficient ring will allow a single
comparison to identify coefficients, sources and objects simultaneously.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

/-- A signature with every kind of primitive index inhabited. -/
abbrev laws : LawTypes where
  Index := Unit
  Input _ := Bool
  Term _ := Bool
  Result _ := Bool
  Detector _ := Bool
  Quantity := Unit
  Value _ := Option Bool
  Predicate := Unit
  Axis := Unit
  Coordinate _ := Bool

/-- A single coordinate with two local data and one generator. -/
abbrev chart : Names Unit := ⟨Unit, fun _ => Bool, id, Unit⟩

/-- Each realization component has two different points. -/
abbrev realizationTypes : RealTypes Unit :=
  ⟨fun _ => Bool, fun _ => Bool, fun _ => Bool⟩

/-- All declared carriers, including the free choice of the coefficient ring. -/
abbrev names (R : Type) : Declarations Unit where
  Source := Bool
  Atom := Bool
  Object := Bool
  Op _ _ := Unit
  law := laws
  Ctx := Unit
  Arrow _ _ := Bool
  Obs _ := ℤ
  Coeff := R
  chart _ := chart
  real := realizationTypes

/-- Every Atom belongs to the selected family. -/
def base : Base Bool Bool := ⟨false, id, fun _ => True, fun _ => True⟩

/-- The two-point source meets the extraction and whole-family finiteness tests. -/
theorem base_valid : base.Valid := ⟨fun _ => Iff.rfl, Set.finite_univ⟩

/-- A unique operation at each ordered pair of objects. -/
def operations : Operations Bool (fun _ _ : Bool => Unit) where
  related F x y := x ∈ F ∧ y ∈ F
  identified F x y := x ∈ F ∧ y ∈ F ∧ x = y
  form _ := false
  compose := ⟨fun _ => (), fun _ _ => ()⟩
  act _ := id

/-- All operations act by identity and preserve the finite family relations. -/
theorem operations_valid : operations.Valid where
  support _ _ _ h := h.elim id fun p => ⟨p.1, p.2.1⟩
  category := ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  unit _ _ := rfl
  mul _ _ _ := rfl

/-- Keeping exactly the same endpoints while collapsing an identity action fails. -/
theorem action_invalid :
    ¬ Operations.Valid { operations with act := fun _ _ => false } :=
  fun h => Bool.false_ne_true (h.unit false true)

/-- Two distinct terms agree on every designated input. -/
def equations : Equations laws :=
  ⟨fun _ => (false, true), fun _ _ => True, fun _ _ x => x,
    fun _ => true, fun _ d x => d = x⟩

/-- All inputs are actually tested. -/
theorem equations_valid : equations.Valid := fun _ _ _ => rfl

/-- Replacing evaluation by the term name violates the law. -/
theorem evaluation_invalid :
    ¬ Equations.Valid { equations with eval := fun _ t _ => t } :=
  fun h => Bool.false_ne_true (h () false trivial)

/-- The only observed invariant value is none, so auxiliary choices need not be unique. -/
def quantities : Quantities Bool laws :=
  ⟨fun _ _ => none, fun _ _ => True, fun _ => True, fun _ _ => false⟩

/-- A monoid of two actual parallel arrows, with true as identity. -/
def arrows : Composition (fun _ _ : Unit => Bool) := ⟨fun _ => true, fun a b => a && b⟩

/-- Both arrows satisfy the category equations. -/
theorem arrows_valid : arrows.Valid where
  left a := by cases a <;> rfl
  right a := by cases a <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- Replacing just the selected identity by the absorbing endomorphism fails. -/
theorem arrows_invalid :
    ¬ Composition.Valid { arrows with unit := fun _ => false } :=
  fun h => Bool.false_ne_true (h.left (i := ()) (j := ()) true)

/-- Every symbolic and object-dependent reading is the zero integer. -/
def context (R : Type) : Context (names R).Reading (names R).Arrow (names R).Obs where
  compose := arrows
  ring _ := inferInstanceAs (CommRing ℤ)
  restrict _ := RingHom.id ℤ
  read _ _ := (0 : ℤ)

/-- Observable restriction and readout commute on both context arrows. -/
theorem context_valid (R : Type) : (context R).Valid :=
  ⟨arrows_valid, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- A singleton cover with all pair and triple faces named explicitly. -/
def cover : Cover (fun _ _ : Unit => Bool) where
  root := ()
  Index := Unit
  piece _ := ()
  pair _ _ := ()
  triple _ _ _ := ()
  inclusion _ := true
  left _ _ := true
  right _ _ := true
  first _ _ _ := true
  outer _ _ _ := true
  last _ _ _ := true

/-- Every visibility requirement is imposed and met on the chosen cover. -/
def coverage (R : Type) : Coverage (names R).Need (names R).Arrow :=
  ⟨fun _ _ => True, fun _ _ => True, fun d => d = cover⟩

/-- Coverage includes both the overlap equations and existence of visible pieces. -/
theorem coverage_valid (R : Type) : (coverage R).Valid arrows := by
  intro d hd
  change d = cover at hd
  subst d
  exact ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ => ⟨(), trivial⟩⟩

/-- With exactly the same chosen cover, making support invisible fails the test. -/
theorem visibility_invalid :
    ¬ Coverage.Valid { coverage ℤ with visible := fun _ _ => False } arrows := by
  intro h
  obtain ⟨_, p⟩ := (h cover rfl).2 (.support false) trivial
  exact p

/-- All support, axis and observable predicates are inhabited. -/
def realization : Realization Bool (fun _ _ : Unit => Bool) realizationTypes :=
  ⟨fun _ _ _ => True, fun _ _ => True, fun _ _ => True, fun _ => id, fun _ => id,
    fun _ => id⟩

/-- Both parallel arrows act by identity. -/
theorem realization_valid : realization.Valid arrows base.member :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ => id, fun _ _ => id, fun _ _ => id,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- A nonidentity observable action at the identity fails even with all readings true. -/
theorem realization_invalid :
    ¬ Realization.Valid { realization with pull := fun _ _ => false } arrows base.member :=
  fun h => Bool.false_ne_true (h.pull_unit () true)

/-- The actual chart relation is X = 0, with identity substitution on both arrows. -/
def raw (R : Type) [CommRing R] : Raw (names R).Arrow (names R).chart R :=
  ⟨fun _ _ => MvPolynomial.X (), fun _ => MvPolynomial.X⟩

/-- The free-polynomial substitutions preserve the relation and compose strictly. -/
theorem raw_valid (R : Type) [CommRing R] : (raw R).Valid arrows where
  stable _ k := by
    change MvPolynomial.map (RingHom.id R) ((raw R).relation () k) ∈ _
    rw [MvPolynomial.map_id]
    exact Ideal.subset_span ⟨k, rfl⟩
  unit _ x := MvPolynomial.map_id x
  mul _ _ x := by
    change MvPolynomial.map (RingHom.id R) x =
      MvPolynomial.map (RingHom.id R) (MvPolynomial.map (RingHom.id R) x)
    simp only [MvPolynomial.map_id]

/-- Replacing the identity variable image by zero fails on the raw polynomial,
even though X and zero have the same class in this chart ring. -/
theorem raw_invalid :
    ¬ Raw.Valid { raw ℤ with image := fun _ _ => 0 } arrows := by
  intro h
  have e := h.unit () (MvPolynomial.X ())
  rw [Raw.substitute_X] at e
  exact MvPolynomial.X_ne_zero () e.symm

/-- Every matching family on this selected cover has a unique root extension. -/
theorem extend (R : Type) [CommRing R] : (raw R).Extends (raw_valid R) cover := by
  intro x _
  refine ⟨x (), fun i => (raw R).restrict_unit (raw_valid R) () _, ?_⟩
  intro y hy
  exact ((raw R).restrict_unit (raw_valid R) () y).symm.trans (hy ())

/-- A full nonempty example over any commutative ring and in either convention. -/
def exampleRecord (m : Mode) (R : Type) [CommRing R] : Record m true Unit where
  names := names R
  data :=
    ⟨base, operations, equations, quantities, context R, coverage R, inferInstanceAs (CommRing R),
      raw R, realization⟩
  valid :=
    { base := base_valid
      operations := operations_valid
      equations := equations_valid
      context := context_valid R
      coverage := coverage_valid R
      raw := raw_valid R
      gluing := by
        intro _ d hd
        change d = cover at hd
        subst d
        exact extend R
      realization := realization_valid }

end SHIGURE.Reconstruction.Geometry.Examples
