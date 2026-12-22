import Formal.SHIGURE.Part7.LocalReconstruction.GeometryConfigurations

/-! # Admission criteria before extraction (Example 22.2b)

## Implementation notes

A single predicate on normalized sources is sufficient for evaluating
extraction, but it may identify different declarations. The three named
parameters are read first. The four tests are queried at every argument,
including unselected parameters. An ordinary extraction predicate uses
singleton parameter types and the fourth test alone.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

/-- The three roles, each with its own carrier and selected value. -/
structure Parameters where
  /-- Chosen vocabulary. -/
  vocabulary : Selection.{u}
  /-- Chosen semantic interpretation. -/
  meaning : Selection.{u}
  /-- Chosen resolution. -/
  resolution : Selection.{u}

/-- Read the declarations and points before forming any test type. -/
def Parameters.rows : Rows Parameters.{u} :=
  (Selection.rows.pair (Selection.rows.pair Selection.rows)).pack
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun p => (p.vocabulary, p.meaning, p.resolution)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Independent admission bits for a normalized source and a candidate Atom. -/
structure Tests (S A : Type u) (p : Parameters.{u}) where
  /-- Vocabulary-level test. -/
  vocabulary : p.vocabulary.Carrier → A → Prop
  /-- Interpretation-dependent test. -/
  meaning : p.meaning.Carrier → S → A → Prop
  /-- Resolution-dependent test. -/
  resolution : p.resolution.Carrier → S → A → Prop
  /-- Direct source semantics. -/
  source : S → A → Prop

/-- Read every test one membership bit at a time. -/
def Tests.rows (S A : Type u) (p : Parameters.{u}) : Rows (Tests S A p) :=
  let atom := Rows.entries fun _ : A => Prop
  let src := Rows.family fun _ : S => atom
  ((Rows.family fun _ : p.vocabulary.Carrier => atom).pair
    ((Rows.family fun _ : p.meaning.Carrier => src).pair
      ((Rows.family fun _ : p.resolution.Carrier => src).pair src))).pack
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
      invFun := fun t => (t.vocabulary, t.meaning, t.resolution, t.source)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- All primitive extraction parameters and their tests. -/
structure Admission (S A : Type u) where
  /-- Chosen parameters, including their types. -/
  parameters : Parameters.{u}
  /-- Test tables for those types. -/
  tests : Tests S A parameters

namespace Admission

variable {S A : Type u}

/-- All admission declarations and tests are reconstructed independently of
the family eventually selected by the source. -/
def rows (S A : Type u) : Rows (Admission S A) :=
  (Parameters.rows.next (V := Tests S A) (Tests.rows S A)).pack
    { toFun := fun t => ⟨t.1, t.2⟩
      invFun := fun d => ⟨d.parameters, d.tests⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Simultaneous admission at a normalized source. -/
def allows (d : Admission S A) (s : S) (a : A) : Prop :=
  d.tests.vocabulary d.parameters.vocabulary.value a ∧
  d.tests.meaning d.parameters.meaning.value s a ∧
  d.tests.resolution d.parameters.resolution.value s a ∧ d.tests.source s a

/-- The combined predicate is computed on the original admission bits. -/
theorem allows_iff (d : Admission S A) (s : S) (a : A) :
    d.allows s a ↔ d.tests.vocabulary d.parameters.vocabulary.value a ∧
      d.tests.meaning d.parameters.meaning.value s a ∧
      d.tests.resolution d.parameters.resolution.value s a ∧ d.tests.source s a :=
  Iff.rfl

/-- Any primitive extraction predicate on normalized sources is allowed. -/
def direct (p : S → A → Prop) : Admission S A :=
  let one : Selection.{u} := ⟨ULift.{u} Unit, ⟨()⟩⟩
  ⟨⟨one, one, one⟩, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => True, p⟩

/-- Singleton auxiliary roles impose no condition on the direct predicate. -/
theorem direct_iff (p : S → A → Prop) (s : S) (a : A) :
    (direct p).allows s a ↔ p s a :=
  ⟨fun h => h.2.2.2, fun h => ⟨trivial, trivial, trivial, h⟩⟩

end Admission

end SHIGURE.Reconstruction.Geometry
