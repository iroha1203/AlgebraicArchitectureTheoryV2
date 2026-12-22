import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientPresentation

/-! # Reading projective equation operations at the universal point

## Implementation notes

Both inputs and outputs are independently validated equation points. The
only extra condition on a finite graph table is naturality. Evaluation at
the actual quotient determines an output point there. Its coordinates are
classes, and any ambient choices are compared modulo the input ideal.
Relational composition of the test tables therefore assembles to substitution.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

noncomputable section

variable {R : Type u} [CommRing R]

/-- A natural graph on the equation subfunctors of Theorem 22.2a(3). -/
structure Graph (P Q : Presentation R) where
  /-- All finite signed tests at each algebra. -/
  table : MapTable (fun A : CommAlgCat.{u} R => P.Point A) (fun A => Q.Point A)
  /-- Reindexing along a test map preserves the observed value. -/
  naturality {A B : CommAlgCat.{u} R} (f : A →ₐ[R] B) (x : P.Point A) :
    Q.push f (table.apply A x) = table.apply B (P.push f x)

namespace Graph

variable {P Q U : Presentation R} {S T : Type u} [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T]

/-- Recover the unique output at an original algebra test. -/
def app (G : Graph P Q) (S : Type u) [CommRing S] [Algebra R S] :
    P.Point S → Q.Point S := G.table.apply (CommAlgCat.of R S)

/-- All raw observations reduce to this single equality. -/
theorem graph_iff (G : Graph P Q) (A : CommAlgCat.{u} R) (x : P.Point A) (y : Q.Point A) :
    G.table.graph A x y ↔ G.app A x = y :=
  G.table.graph_iff A x y

/-- Naturality on unbundled algebra tests. -/
theorem natural (G : Graph P Q) (f : S →ₐ[R] T) (x : P.Point S) :
    Q.push f (G.app S x) = G.app T (P.push f x) :=
  G.naturality (A := CommAlgCat.of R S) (B := CommAlgCat.of R T) f x

/-- Pointwise equality recovers every finite test, including rejections. -/
@[ext] theorem ext {G H : Graph P Q}
    (h : ∀ (A : CommAlgCat.{u} R) (x : P.Point A), G.app A x = H.app A x) : G = H := by
  have e : G.table = H.table := MapTable.ext h
  cases G
  cases H
  cases e
  rfl

/-- The generic output lives over the full coordinate quotient. -/
def generic (G : Graph P Q) : Q.Point P.Coord := G.app P.Coord P.universal

/-- A single test recovers every value by transporting the generic point. -/
theorem generic_eval (G : Graph P Q) (x : P.Point S) :
    Q.push (P.ev x) G.generic = G.app S x := by
  rw [generic, G.natural, P.push_universal]

/-- Pull every target coordinate back by the observed generic point. -/
def pull (G : Graph P Q) : Q.Coord →ₐ[R] P.Coord := Q.ev G.generic

/-- All linear coordinates of the generic value equal the recovered classes. -/
theorem pull_coord (G : Graph P Q) (l : Module.Dual R Q.ambient) :
    G.pull (Q.coord l) = G.generic.val l := Q.ev_coord _ _

/-- Theorem 22.2a(3) for all functions on the target equation carrier. -/
theorem ev_app (G : Graph P Q) (x : P.Point S) :
    Q.ev (G.app S x) = (P.ev x).comp G.pull := by
  rw [← G.generic_eval, Q.ev_push]
  rfl

/-- Construct the independently testable graph from an arbitrary quotient map. -/
def read (f : Q.Coord →ₐ[R] P.Coord) : Graph P Q where
  table := MapTable.read fun _ x => Q.pointOf ((P.ev x).comp f)
  naturality {A B} g x := by
    rw [MapTable.apply_read, MapTable.apply_read]
    apply (Q.pointEquiv B).injective
    change Q.ev _ = Q.ev _
    rw [Q.ev_push, Q.ev_pointOf, Q.ev_pointOf, P.ev_push]
    rfl

/-- The reading precomposes the evaluation homomorphism at the input.
Simplification removes graph reading and gives the point of the composite. -/
@[simp] theorem app_read (f : Q.Coord →ₐ[R] P.Coord) (x : P.Point S) :
    (read f).app S x = Q.pointOf ((P.ev x).comp f) := by
  simp only [app, read, MapTable.apply_read]

/-- Reading the graph before evaluating at the quotient loses no homomorphisms.
Simplification cancels both conversions and leaves the supplied homomorphism. -/
@[simp] theorem pull_read (f : Q.Coord →ₐ[R] P.Coord) : (read f).pull = f := by
  rw [pull, generic, app_read, Q.ev_pointOf, P.ev_universal]
  rfl

/-- Evaluating first loses no finite observations.
Simplification cancels both conversions and leaves the supplied graph. -/
@[simp] theorem read_pull (G : Graph P Q) : read G.pull = G := by
  apply ext
  intro A x
  rw [app_read, ← G.ev_app, Q.pointOf_ev]

/-- All natural finite graph tables are exactly the contravariant algebra maps. -/
def equiv (P Q : Presentation R) : (Q.Coord →ₐ[R] P.Coord) ≃ Graph P Q :=
  ⟨read, pull, pull_read, read_pull⟩

/-- Two graphs agree if and only if their single generic outputs agree. -/
theorem generic_injective : Function.Injective (generic (P := P) (Q := Q)) :=
  fun _ _ h => (equiv P Q).symm.injective (congrArg Q.ev h)

/-- The diagonal is the identity operation. -/
def identity (P : Presentation R) : Graph P P := read (AlgHom.id R _)

/-- All equation solutions are fixed.
Simplification removes the identity graph application. -/
@[simp] theorem app_identity (x : P.Point S) : (identity P).app S x = x := by
  rw [identity, app_read]
  exact P.pointOf_ev _

/-- Identity is read at the quotient by the identity of the algebra.
Simplification replaces the pullback of the identity graph by the algebra identity. -/
@[simp] theorem pull_identity (P : Presentation R) :
    (identity P).pull = AlgHom.id R _ := pull_read _

/-- Composition is the original relation over all intermediate solutions. -/
def comp (G : Graph P Q) (H : Graph Q U) : Graph P U where
  table := G.table.comp H.table
  naturality f x := by
    rw [MapTable.apply_comp, MapTable.apply_comp, H.naturality, G.naturality]

/-- The composite acts in the original order.
Simplification replaces an applied composite by nested applications to the two factors. -/
@[simp] theorem app_comp (G : Graph P Q) (H : Graph Q U) (x : P.Point S) :
    (G.comp H).app S x = H.app S (G.app S x) :=
  MapTable.apply_comp G.table H.table (CommAlgCat.of R S) x

/-- Relational composition is substitution in the quotient, in reversed order. -/
theorem pull_comp (G : Graph P Q) (H : Graph Q U) :
    (G.comp H).pull = G.pull.comp H.pull := by
  rw [pull, generic, app_comp, H.ev_app]
  rfl

/-- All ambient representatives of one recovered coordinate on every solution. -/
def Represents (G : Graph P Q) (l : Module.Dual R Q.ambient) (p : Sym R P.ambient) : Prop :=
  ∀ (A : CommAlgCat.{u} R) (x : P.Point A),
    SymmetricAlgebra.lift x.val p = (G.app A x).val l

/-- Ambient equality on this subfunctor is equality of classes. -/
theorem represents_iff (G : Graph P Q) (l : Module.Dual R Q.ambient) (p : Sym R P.ambient) :
    G.Represents l p ↔ P.classOf p = G.pull (Q.coord l) := by
  constructor
  · intro h
    rw [G.pull_coord]
    have e := h (CommAlgCat.of R P.Coord) P.universal
    rw [← P.ev_classOf, P.ev_universal] at e
    exact e
  · intro h A x
    rw [← P.ev_classOf, h, ← Q.ev_coord, G.ev_app]
    rfl

/-- Representatives exist, and the difference between any two lies in the ideal. -/
theorem representatives (G : Graph P Q) (l : Module.Dual R Q.ambient) :
    ∃ p, ∀ q, G.Represents l q ↔ q - p ∈ P.ideal := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (G.pull (Q.coord l))
  refine ⟨p, fun q => ?_⟩
  rw [G.represents_iff, ← P.classOf_eq, show P.classOf p = _ from hp]

end Graph

end

end SHIGURE.Reconstruction.ProjectiveEquation
