import Formal.SHIGURE.Part7.LocalReconstruction.FiniteTables
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialNaturalMaps
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.MvPolynomial.Monad

/-! # Polynomial operations from compatible finite graph tables

## Implementation notes

Theorem 22.2a(3) uses every commutative test algebra, so the table index lives
one universe higher than a carrier. A graph stores finite truth tables and a
naturality condition on singleton readings. It contains no coefficient tuple.
The generic polynomial algebra is itself one of the tests. Restricting to
points of the base ring would miss coefficients over a finite field.

The unlifted coordinate types used in Example 8.15 may be smaller than the
base ring. For the same-universe presentation of Part 3 we give an explicit
equivalence with its independent natural families.
-/

universe u v

namespace SHIGURE.Reconstruction.Polynomial

open MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

noncomputable section

/-- Theorem 22.2a(3). All finite parts of a free operation graph, with the
single-output and naturality conditions on their singleton readings. -/
structure Graph (R : Type u) [CommRing R] (ι κ : Type v) where
  /-- Tests at different algebras and inputs may occur in a single finite table. -/
  table : MapTable (fun A : CommAlgCat.{max u v} R => ι → A) (fun A => κ → A)
  /-- The recovered value commutes with every test algebra homomorphism. -/
  naturality {A B : CommAlgCat.{max u v} R} (f : A →ₐ[R] B) (x : ι → A) (j : κ) :
    f (table.apply A x j) = table.apply B (f ∘ x) j

namespace Graph

variable {R : Type u} [CommRing R] {ι κ τ : Type v}

/-- Read the unique output for an input over an unbundled test algebra. -/
def app (G : Graph R ι κ) (S : Type (max u v)) [CommRing S] [Algebra R S] :
    (ι → S) → κ → S :=
  G.table.apply (CommAlgCat.of R S)

/-- On each graph slot a singleton reading is equivalent to the value equation. -/
theorem graph_iff (G : Graph R ι κ) (A : CommAlgCat.{max u v} R) (x : ι → A) (y : κ → A) :
    G.table.graph A x y ↔ G.app A x = y :=
  G.table.graph_iff A x y

/-- Equality on recovered values detects equality on every finite graph table. -/
@[ext] theorem ext {G H : Graph R ι κ}
    (h : ∀ (A : CommAlgCat.{max u v} R) (x : ι → A), G.app A x = H.app A x) : G = H := by
  have e : G.table = H.table := MapTable.ext h
  cases G
  cases H
  cases e
  rfl

/-- Read an ambient polynomial tuple on all algebras and on all finite supports. -/
def readPolynomial (p : κ → MvPolynomial ι R) : Graph R ι κ where
  table := MapTable.read fun _ x j => aeval x (p j)
  naturality f x j := by
    rw [MapTable.apply_read, MapTable.apply_read]
    exact comp_aeval_apply x f (p j)

/-- Simp reduces a graph value to ordinary substitution into a coordinate polynomial. -/
@[simp] theorem app_readPolynomial (p : κ → MvPolynomial ι R)
    (S : Type (max u v)) [CommRing S] [Algebra R S] (x : ι → S) (j : κ) :
    (readPolynomial p).app S x j = aeval x (p j) :=
  by simp only [app, readPolynomial, MapTable.apply_read]

/-- A retained translation of the integer line accepts the true output and
rejects an incorrect one on the same input. -/
theorem translation_slots :
    let G := readPolynomial (fun _ : Fin 1 => (X 0 : MvPolynomial (Fin 1) ℤ) + 1)
    let A := CommAlgCat.of ℤ ℤ
    G.table.graph A 0 1 ∧ ¬ G.table.graph A 0 0 := by
  intro G A
  rw [graph_iff, graph_iff]
  have h : G.app ℤ 0 = 1 := by
    funext i
    simp [G]
  exact ⟨h, fun hz => one_ne_zero (congrFun (h.symm.trans hz) 0)⟩

/-- The general tuple in the polynomial algebra supplies the coefficients.
No search for a representing map is involved. -/
def polynomial (G : Graph R ι κ) : κ → MvPolynomial ι R :=
  G.app (MvPolynomial ι R) X

/-- Theorem 22.2a(3). Substitution in the general tuple recovers every input.
The test map here is the actual evaluation homomorphism. -/
theorem aeval_polynomial (G : Graph R ι κ)
    (S : Type (max u v)) [CommRing S] [Algebra R S] (x : ι → S) (j : κ) :
    aeval x (G.polynomial j) = G.app S x j := by
  have h := G.naturality (A := CommAlgCat.of R (MvPolynomial ι R)) (B := CommAlgCat.of R S)
    (aeval x) X j
  simpa only [polynomial, app, Function.comp_def, aeval_X] using h

/-- Simp cancels extraction after reading and leaves the original polynomial tuple. -/
@[simp] theorem polynomial_readPolynomial (p : κ → MvPolynomial ι R) :
    (readPolynomial p).polynomial = p := by
  funext j
  rw [polynomial, app_readPolynomial, aeval_X_left_apply]

/-- Simp cancels reading after extraction and leaves the original graph. -/
@[simp] theorem readPolynomial_polynomial (G : Graph R ι κ) :
    readPolynomial G.polynomial = G := by
  apply ext
  intro A x
  funext j
  rw [app_readPolynomial, aeval_polynomial]

/-- Theorem 22.2a(3). Ambient polynomials and natural finite graphs correspond
bijectively, including empty input and output families. -/
def polynomialEquiv (R : Type u) [CommRing R] (ι κ : Type v) :
    (κ → MvPolynomial ι R) ≃ Graph R ι κ where
  toFun := readPolynomial
  invFun := polynomial
  left_inv := polynomial_readPolynomial
  right_inv := readPolynomial_polynomial

/-- The identity graph in free coordinates retains its full diagonal. -/
def identity (R : Type u) [CommRing R] (ι : Type v) : Graph R ι ι :=
  readPolynomial X

/-- Simp removes the identity graph and leaves its input. -/
@[simp] theorem app_identity (S : Type (max u v)) [CommRing S] [Algebra R S] (x : ι → S) :
    (identity R ι).app S x = x := by
  funext i
  rw [identity, app_readPolynomial, aeval_X]

/-- Compose by existential quantification over the intermediate tuple in (22.1). -/
def comp (G : Graph R ι κ) (H : Graph R κ τ) : Graph R ι τ where
  table := G.table.comp H.table
  naturality {A B} f x j := by
    rw [MapTable.apply_comp, MapTable.apply_comp, H.naturality]
    exact congrArg (fun z => H.table.apply B z j) (funext (G.naturality f x))

/-- Simp evaluates a relational composite as two successive graph applications. -/
@[simp] theorem app_comp (G : Graph R ι κ) (H : Graph R κ τ)
    (S : Type (max u v)) [CommRing S] [Algebra R S] (x : ι → S) :
    (G.comp H).app S x = H.app S (G.app S x) :=
  by simp only [app, comp, MapTable.apply_comp]

/-- Assembling a composite gives substitution into the second tuple of polynomials. -/
theorem polynomial_comp (G : Graph R ι κ) (H : Graph R κ τ) (j : τ) :
    (G.comp H).polynomial j = bind₁ G.polynomial (H.polynomial j) := by
  change (G.comp H).app (MvPolynomial ι R) X j = aeval G.polynomial (H.polynomial j)
  rw [app_comp, aeval_polynomial]
  rfl

section Coefficients

variable {S T : Type u} [CommRing S] [CommRing T]

/-- View a test algebra as an algebra over the original ring by restriction of scalars. -/
abbrev restrictTest (φ : R →+* S) (A : CommAlgCat.{v} S) : CommAlgCat.{v} R := by
  letI : Algebra R A := Algebra.compHom A φ
  exact CommAlgCat.of R A

/-- Every homomorphism of tests over the new ring is also one over the old ring. -/
def restrictTestMap (φ : R →+* S) {A B : CommAlgCat.{v} S} (f : A →ₐ[S] B) :
    restrictTest φ A →ₐ[R] restrictTest φ B :=
  { f.toRingHom with commutes' := fun r => f.commutes (φ r) }

/-- Coefficient change restricts the table to tests over the new ring. -/
def change (G : Graph R ι κ) (φ : R →+* S) : Graph S ι κ where
  table := MapTable.read fun A => G.table.apply (restrictTest φ A)
  naturality {A B} f x j := by
    rw [MapTable.apply_read, MapTable.apply_read]
    exact G.naturality (restrictTestMap φ f) x j

/-- The restricted graph reads exactly the original singleton output. -/
theorem app_change (G : Graph R ι κ) (φ : R →+* S) (A : CommAlgCat.{max u v} S)
    (x : ι → A) : (G.change φ).app A x = G.app (restrictTest φ A) x :=
  by simp only [app, change, MapTable.apply_read]

/-- Theorem 22.2a(3). Restriction on independent tables carries the general
tuple to the polynomial tuple with the given coefficient change. -/
theorem polynomial_change (G : Graph R ι κ) (φ : R →+* S) (j : κ) :
    (G.change φ).polynomial j = MvPolynomial.map φ (G.polynomial j) := by
  have he : G.change φ = readPolynomial (fun i => MvPolynomial.map φ (G.polynomial i)) := by
    apply ext
    intro A x
    funext i
    rw [app_change, app_readPolynomial, ← aeval_polynomial]
    exact (eval₂_map φ x (algebraMap S A) (G.polynomial i)).symm
  rw [he, polynomial_readPolynomial]

/-- The unit comparison for every finite graph over every test algebra. -/
theorem change_id (G : Graph R ι κ) : G.change (RingHom.id R) = G := by
  apply (polynomialEquiv R ι κ).symm.injective
  change (G.change (RingHom.id R)).polynomial = G.polynomial
  funext j
  rw [polynomial_change, MvPolynomial.map_id]

/-- The composition comparison for unrestricted successive coefficient changes. -/
theorem change_comp (G : Graph R ι κ) (φ : R →+* S) (ψ : S →+* T) :
    (G.change φ).change ψ = G.change (ψ.comp φ) := by
  apply (polynomialEquiv T ι κ).symm.injective
  change ((G.change φ).change ψ).polynomial = (G.change (ψ.comp φ)).polynomial
  funext j
  rw [polynomial_change, polynomial_change, polynomial_change, MvPolynomial.map_map]

/-- Restricting the graph of a composite retains the same intermediate tuples. -/
theorem comp_change (G : Graph R ι κ) (H : Graph R κ τ) (φ : R →+* S) :
    (G.comp H).change φ = (G.change φ).comp (H.change φ) := by
  apply ext
  intro A x
  rw [app_change, app_comp, app_comp, app_change, app_change]

end Coefficients

section NaturalMaps

variable {α β : Type u}

/-- Assemble an actual Part 3 natural operation from the singleton outputs. -/
def natural (G : Graph R α β) : NaturalMap R α β where
  app S _ _ := G.app S
  naturality {S T} _ _ _ _ f x j :=
    G.naturality (A := CommAlgCat.of R S) (B := CommAlgCat.of R T) f x j

/-- Read the finite graph observations of a Part 3 natural operation. -/
def read (F : NaturalMap R α β) : Graph R α β where
  table := MapTable.read fun A => F.app A
  naturality f x j := by
    rw [MapTable.apply_read, MapTable.apply_read]
    exact F.naturality f x j

/-- Simp evaluates a graph read from an operation by applying the component at the test algebra. -/
@[simp] theorem app_read (F : NaturalMap R α β) (S : Type u) [CommRing S] [Algebra R S]
    (x : α → S) : (read F).app S x = F.app S x :=
  by simp only [app, read, MapTable.apply_read]

/-- Simp cancels assembly after reading and leaves the natural operation. -/
@[simp] theorem natural_read (F : NaturalMap R α β) : (read F).natural = F := by
  apply NaturalMap.ext
  intro S _ _
  exact funext (app_read F S)

/-- Simp cancels reading after assembly and leaves the entire finite table family. -/
@[simp] theorem read_natural (G : Graph R α β) : read G.natural = G :=
  ext fun A x => app_read _ A x

/-- Theorem 22.2a(3). Equivalence at each primitive with the actual maps of Lemma 8.4. -/
def equiv (R : Type u) [CommRing R] (α β : Type u) : NaturalMap R α β ≃ Graph R α β where
  toFun := read
  invFun := natural
  left_inv := natural_read
  right_inv := read_natural

/-- The Part 3 extraction agrees with the universal tuple of the graph. -/
theorem extract_natural (G : Graph R α β) : extract G.natural = G.polynomial := rfl

end NaturalMaps

end Graph

end

end SHIGURE.Reconstruction.Polynomial
