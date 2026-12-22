import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAlgorithm

/-! # Theory indices of the finite completion algorithm

Theorem 8.12 indexes a completion by a theory functor and a natural
identification on the fixed shape. Here the finite input consists of their
generator translations and component labels, with proofs of their meaning.
The only equality procedure needed by Theorem 23.2 is the one on the
specified groupoid of comparisons. The state equations still have to be
checked on the actual tables.

## Implementation notes

Two paths of noninvertible interpretations need not lie in the groupoid
of comparisons. Comparing them by a separate equality procedure could
require more than the given finite input. Instead, use functoriality for
path equations and naturality for fixed squares after checking the two
vertex labels. The proofs of the functor and natural isomorphism are
erased. No value of a candidate model occurs in these proofs.
-/

universe u v w r s t z k l b c

namespace SHIGURE.FiniteDetermination.Search.Diagram

open CategoryTheory Observation Labeling Presentation

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {V : Type t} [Quiver.{z} V]
variable {W : Type k} [Quiver.{l} W] (D : Diagram L P V) (R : HomRel (Paths V))

/-- Finite description of the theory functors used as types in Theorem 8.12.
The words themselves are fields of the diagram input. -/
structure FunctorTypes where
  /-- Named vertices and generating edges. -/
  graph : Generators V
  /-- All specified relations between paths. -/
  equations : Enumeration (Equation R)
  /-- The type is a functor on the given quotient with exactly these translations. -/
  chart : ∀ p, ∃ X : Shape R ⥤ Theory.{u}, read R X = D.theory p

variable {D R} (T : D.FunctorTypes R)

namespace FunctorTypes

/-- A theory functor sends each relation in the presentation to an equality. -/
theorem respects (T : D.FunctorTypes R) (p : P) (e : Equation R) :
    (Paths.lift (D.theory p)).map e.2.2.val.1 = (Paths.lift (D.theory p)).map e.2.2.val.2 := by
  obtain ⟨X,hX⟩ := T.chart p
  rw [← hX]
  exact read_equation R X e

/-- Reconstruct the ambient theory functor in canonical coordinates. -/
noncomputable def ambient (p : P) : Shape R ⥤ Theory.{u} :=
  lift R (D.theory p) (T.respects p)

/-- The canonical functor is exactly the one read from the given type. -/
theorem ambient_eq (p : P) (X : Shape R ⥤ Theory.{u}) (h : read R X = D.theory p) :
    T.ambient p = X :=
  (unique R (D.theory p) (T.respects p) X h).symm

/-- Compute all ambient tests. Functoriality discharges only the theory
components of relations, leaving state maps and laws to the traversal. -/
def tests : D.Tests R where
  graph := T.graph
  equations := T.equations
  test _ _ := true
  correct p e := iff_of_true rfl (T.respects p e)

end FunctorTypes

variable {K : HomRel (Paths W)} (ι : Shape K ⥤ Shape R)

/-- Fixed theory data of Theorem 8.12. Apart from the fixed diagram itself,
only the corresponding theory comparisons are specified. -/
structure FixedTypes where
  /-- The independent finite inventory of the fixed graph. -/
  graph : Generators W
  /-- Images of the fixed generators. -/
  route : ∀ e : Generators.Edge W, Quiver.Path (atVertex ι e.1) (atVertex ι e.2.1)
  /-- Paths read the specified shape map. -/
  route_eq : ∀ e, path R (route e) = ι.map (edge K e.2.2)
  /-- The given fixed diagram in its original tables. -/
  values : FixedValues L W
  /-- The fixed tables define a functor. -/
  lawful : ∀ e : Equation K, (Paths.lift values.quiver).map e.2.2.val.1 =
    (Paths.lift values.quiver).map e.2.2.val.2
  /-- Theory component of the identification at each fixed position. -/
  pin : ∀ (p : P) (a : W), (D.index (atVertex ι a)).obj p ⟶ (values.node a).index
  /-- These labels read the natural isomorphism to the projected fixed diagram. -/
  natural : ∀ p, ∃ γ : ι ⋙ T.ambient p ≅
      lift K values.quiver lawful ⋙
        Pseudofunctor.CoGrothendieck.forget (Theory.modelSemantics.{u}).toPseudoFunctor',
    ∀ a, (γ.app (vertex K a)).hom = (L.theoryIso (pin p a)).hom

namespace FixedTypes

variable {T ι} (F : FixedTypes T ι)

/-- The generator square for the prescribed labels follows from the type,
even when the interpretation on the fixed edge is noninvertible. -/
theorem square (p : P) (e : Generators.Edge W) :
    (Paths.lift (D.theory p)).map (F.route e) ≫ (L.theoryIso (F.pin p e.2.1)).hom =
      (L.theoryIso (F.pin p e.1)).hom ≫ Theory.ofInterpretation (F.values.word e) := by
  obtain ⟨γ,h⟩ := F.natural p
  have eq := γ.hom.naturality (edge K e.2.2)
  change (T.ambient p).map (ι.map (edge K e.2.2)) ≫ (γ.app (vertex K e.2.1)).hom =
    (γ.app (vertex K e.1)).hom ≫ ((lift K F.values.quiver F.lawful).map (edge K e.2.2)).base at eq
  rw [← F.route_eq e, h, h, lift_edge] at eq
  exact eq

variable (q : TheoryEquality L)

/-- Compile the fixed input to the tests of the finite traversal. The
comparison with the specified component uses equality in the given groupoid.
Alternative names for the same interpretation are retained. -/
def fixed : D.Fixed ι where
  graph := F.graph
  route := F.route
  route_eq := F.route_eq
  values := F.values
  lawful := F.lawful
  accept p a g := q.test g (F.pin p a)
  test _ _ _ _ := true
  correct p e f g hf hg := by
    rw [(q.correct _ _ _ _).mp hf, (q.correct _ _ _ _).mp hg]
    exact iff_of_true rfl (F.square p e)

/-- Checking a fixed component is exactly equality with the given
interpretation. No other equality test is used, even at isolated vertices. -/
theorem accept_iff (p : P) (a : W)
    (f : (D.index (atVertex ι a)).obj p ⟶ (F.values.node a).index) :
    (F.fixed q).accept p a f = true ↔
      (L.theoryIso f).hom = (L.theoryIso (F.pin p a)).hom :=
  q.correct _ _ _ _

/-- Every accepted semantic identification lies over the prescribed
projection. Conversely every such natural isomorphism has a permitted name. -/
theorem covers_iff (x : D.Solution R) (α : ι ⋙ x.diagram ≅ (F.fixed q).diagram) :
    (∃ g : (F.fixed q).Types x, ∀ a,
      (α.app (vertex K a)).hom.base = (L.theoryIso (g a).val).hom) ↔
    ∀ a, (α.app (vertex K a)).hom.base = (L.theoryIso (F.pin x.raw.tag a)).hom := by
  constructor
  · rintro ⟨g,h⟩ a
    exact (h a).trans ((F.accept_iff q _ a _).mp (g a).property)
  · intro h
    exact ⟨fun a => ⟨F.pin x.raw.tag a,(F.accept_iff q _ a _).mpr rfl⟩,h⟩

variable {B : Type b} [Groupoid.{c} B] (J : Catalogue I) (C : Catalogue P)
  (witnesses : Batch B) (d : Restrictions (F.fixed q).Solution B)

/-- Theorem 23.2 with the indices of Theorem 8.12. The entire run uses
only the two catalogues, equality for permitted comparisons, finite tables,
witness choices and the specified terminating restriction procedures. -/
def run : Run d.Record :=
  completion (F.fixed q) T.tests J C q witnesses d

/-- Each admissible fixed identification and selection of witnesses is
present, together with every actual comparison over an allowed type label. -/
theorem complete (x y : d.Record)
    (f : Fixed.Solution.NativeSquare x.data.1 y.data.1 × (x.data.2 ⟶ y.data.2))
    (hf : (d.compare x.data y.data).valid
      ((Fixed.Solution.homEquiv x.data.1 y.data.1).symm f.1,f.2)) :
    let output := (F.run q J C witnesses d).output
    x ∈ output.objects.values ∧
      (completionHom d x y).symm ⟨f,hf⟩ ∈ (output.arrows x y).values :=
  ⟨(F.run q J C witnesses d).output.objects.complete _,
    ((F.run q J C witnesses d).output.arrows x y).complete _⟩

/-- A rejection certificate rules out exactly all native completions over
these indices, with all witness and evaluation conditions imposed. -/
theorem replay (log : List Block × Block) :
    let r := F.run q J C witnesses d
    r.replay log = true ↔ log = r.certificate ∧
      IsEmpty {p : (Σ x : D.Native R, (F.fixed q).Fixing ((D.nativeEquiv R).symm x)) × B //
        d.objects.valid ((completionEquiv (F.fixed q)).symm p.1,p.2)} :=
  completion_replay (F.fixed q) T.tests J C q witnesses d log

end FixedTypes

end SHIGURE.FiniteDetermination.Search.Diagram
