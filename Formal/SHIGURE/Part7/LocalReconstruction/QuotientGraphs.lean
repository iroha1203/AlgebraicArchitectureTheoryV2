import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialIdeals

/-! # Reconstructing maps of equation subfunctors

## Implementation notes

In Theorem 22.2a(3) a graph starts with finite observations on solutions and
naturality for every algebra map. We use the quotient itself as a test algebra
to construct the corresponding algebra homomorphism. Storing an ambient
polynomial per output instead would distinguish representatives that agree on
all solutions. The local graphs compose by the relational formula (22.1).
-/

universe u

namespace SHIGURE.Reconstruction.Equation

open MvPolynomial

noncomputable section

variable {R : Type u} [CommRing R]

/-- A natural operation between two equality-defined carriers, presented entirely
by compatible finite graphs and their singleton conditions. -/
structure Graph (P Q : Presentation R) where
  /-- All finite input/output tests, including negative observations. -/
  table : MapTable (fun A : CommAlgCat.{u} R => P.Point A) (fun A => Q.Point A)
  /-- Forward transport of the graph along any test algebra map. -/
  naturality {A B : CommAlgCat.{u} R} (f : A →ₐ[R] B) (x : P.Point A) :
    Q.push f (table.apply A x) = table.apply B (P.push f x)

namespace Graph

variable {P Q U : Presentation R}

/-- The unique output is itself a tuple satisfying the target equations. -/
def app (G : Graph P Q) (S : Type u) [CommRing S] [Algebra R S] :
    P.Point S → Q.Point S := G.table.apply (CommAlgCat.of R S)

/-- Each singleton graph observation is equivalent to the recovered value equation. -/
theorem graph_iff (G : Graph P Q) (A : CommAlgCat.{u} R) (x : P.Point A) (y : Q.Point A) :
    G.table.graph A x y ↔ G.app A x = y :=
  G.table.graph_iff A x y

/-- Values at all test algebras detect equality of the entire families of tables. -/
@[ext] theorem ext {G H : Graph P Q}
    (h : ∀ (A : CommAlgCat.{u} R) (x : P.Point A), G.app A x = H.app A x) : G = H := by
  have e : G.table = H.table := MapTable.ext h
  cases G
  cases H
  cases e
  rfl

/-- Read the graph on points by precomposing the substitution homomorphism. -/
def read (f : Q.Coord →ₐ[R] P.Coord) : Graph P Q where
  table := MapTable.read fun _ x => Q.pointOf ((P.ev x).comp f)
  naturality {A B} g x := by
    rw [MapTable.apply_read, MapTable.apply_read]
    apply (Q.pointEquiv B).injective
    change Q.ev _ = Q.ev _
    rw [Q.ev_push, Q.ev_pointOf, Q.ev_pointOf, P.ev_push]
    rfl

/-- Simp evaluates a read graph by taking the point of the composite substitution map. -/
@[simp] theorem app_read (f : Q.Coord →ₐ[R] P.Coord)
    (S : Type u) [CommRing S] [Algebra R S] (x : P.Point S) :
    (read f).app S x = Q.pointOf ((P.ev x).comp f) := by
  simp only [app, read, MapTable.apply_read]

/-- Theorem 22.2a(3). Assemble the quotient homomorphism at the universal tuple.
The direction is contravariant in the carriers. -/
def pull (G : Graph P Q) : Q.Coord →ₐ[R] P.Coord :=
  Q.ev (G.app P.Coord P.universal)

/-- Each image of a variable is exactly the observed coordinate class. -/
theorem pull_X (G : Graph P Q) (j : Fin Q.rank) :
    G.pull (Q.classOf (X j)) = (G.app P.Coord P.universal).val j :=
  Q.ev_X _ j

/-- Theorem 22.2a(3). Naturality for the unique substitution out of the generic
test object gives the evaluation formula on the entire coordinate algebra. -/
theorem ev_app (G : Graph P Q) (S : Type u) [CommRing S] [Algebra R S] (x : P.Point S) :
    Q.ev (G.app S x) = (P.ev x).comp G.pull := by
  have e := G.naturality (A := CommAlgCat.of R P.Coord) (B := CommAlgCat.of R S)
    (P.ev x) P.universal
  change Q.push (P.ev x) (G.app P.Coord P.universal) =
    G.app S (P.push (P.ev x) P.universal) at e
  rw [P.push_universal] at e
  rw [← e, Q.ev_push]
  rfl

/-- Every coordinate of every recovered output is the evaluation of a quotient class. -/
theorem app_val (G : Graph P Q) (S : Type u) [CommRing S] [Algebra R S]
    (x : P.Point S) (j : Fin Q.rank) :
    (G.app S x).val j = P.ev x (G.pull (Q.classOf (X j))) := by
  rw [← Q.ev_X, G.ev_app, AlgHom.comp_apply]

/-- Simp cancels pullback after reading and leaves the quotient homomorphism. -/
@[simp] theorem pull_read (f : Q.Coord →ₐ[R] P.Coord) : (read f).pull = f := by
  rw [pull, app_read, Q.ev_pointOf, P.ev_universal]
  rfl

/-- Simp cancels reading after pullback and leaves the entire graph on the equation domains. -/
@[simp] theorem read_pull (G : Graph P Q) : read G.pull = G := by
  apply ext
  intro A x
  rw [app_read, ← G.ev_app, Q.pointOf_ev]

/-- Theorem 22.2a(3). This is a bijection for every pair of fixed equation
carriers, without requiring a map or its restriction to be invertible. -/
def equiv (P Q : Presentation R) : (Q.Coord →ₐ[R] P.Coord) ≃ Graph P Q where
  toFun := read
  invFun := pull
  left_inv := pull_read
  right_inv := read_pull

/-- The identity table tests equality of solutions. -/
def identity (P : Presentation R) : Graph P P where
  table := MapTable.read fun _ => id
  naturality f x := by rw [MapTable.apply_read, MapTable.apply_read]; rfl

/-- Simp removes the identity graph and leaves the input test point. -/
@[simp] theorem app_identity (S : Type u) [CommRing S] [Algebra R S] (x : P.Point S) :
    (identity P).app S x = x := by
  simp only [app, identity, MapTable.apply_read, id_eq]

/-- Relational composition searches over the full carrier of intermediate solutions. -/
def comp (G : Graph P Q) (H : Graph Q U) : Graph P U where
  table := G.table.comp H.table
  naturality f x := by
    rw [MapTable.apply_comp, MapTable.apply_comp, H.naturality, G.naturality]

/-- Simp evaluates a composite as two successive applications on the same test algebra. -/
@[simp] theorem app_comp (G : Graph P Q) (H : Graph Q U)
    (S : Type u) [CommRing S] [Algebra R S] (x : P.Point S) :
    (G.comp H).app S x = H.app S (G.app S x) := by
  simp only [app, comp, MapTable.apply_comp]

/-- Simp reduces the pullback of the identity graph to the identity of the quotient algebra. -/
@[simp] theorem pull_identity (P : Presentation R) : (identity P).pull = AlgHom.id R _ := by
  rw [pull, app_identity, P.ev_universal]

/-- Theorem 22.2a(3). Composition is substitution in the quotient algebras. -/
theorem pull_comp (G : Graph P Q) (H : Graph Q U) :
    (G.comp H).pull = G.pull.comp H.pull := by
  rw [pull, app_comp, H.ev_app]
  rfl

end Graph

end

end SHIGURE.Reconstruction.Equation
