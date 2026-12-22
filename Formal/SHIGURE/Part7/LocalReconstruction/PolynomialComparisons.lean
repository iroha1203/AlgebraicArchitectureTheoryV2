import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialGraphs
import Formal.SHIGURE.Part3.ConstrainedChanges.NaturalLinearMatrices

/-! # Natural linear comparison graphs on free carriers

## Implementation notes

Theorem 22.2a(3) keeps linear state comparisons distinct from arbitrary
polynomial operations. The additive and scalar equations are checked on
singleton outputs at each algebra. This tests the original arrow condition
even when an input or output has rank zero. Restricting to isomorphisms
would lose legitimate comparisons, including the zero map below.
-/

universe u

namespace SHIGURE.Reconstruction.Polynomial

open MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

noncomputable section

/-- A state comparison is required to preserve addition and scalar action at
every test algebra, independently of any choice of a matrix. -/
structure LinearGraph (R : Type u) [CommRing R] (ι κ : Type u) where
  /-- The full finite graph tables of the comparison. -/
  graph : Graph R ι κ
  /-- Addition preservation on the singleton readings. -/
  add (A : CommAlgCat.{u} R) (x y : ι → A) :
    graph.app A (x + y) = graph.app A x + graph.app A y
  /-- Linearity uses the scalars of the test algebra itself. -/
  smul (A : CommAlgCat.{u} R) (a : A) (x : ι → A) :
    graph.app A (a • x) = a • graph.app A x

namespace LinearGraph

variable {R S T ι κ τ : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Agreement of the original graph tables determines a comparison. -/
@[ext] theorem ext {F G : LinearGraph R ι κ} (h : F.graph = G.graph) : F = G := by
  cases F
  cases G
  cases h
  rfl

/-- Recover the actual family of linear maps in Part 3, Lemma 8.4. -/
def natural (G : LinearGraph R ι κ) : NaturalLinearMap R ι κ where
  app A _ _ :=
    { toFun := G.graph.app A
      map_add' := G.add (CommAlgCat.of R A)
      map_smul' := G.smul (CommAlgCat.of R A) }
  naturality := G.graph.natural.naturality

/-- Reading a natural family of linear maps retains the additive and scalar laws. -/
def read (F : NaturalLinearMap R ι κ) : LinearGraph R ι κ where
  graph := Graph.read F.toNaturalMap
  add A x y := by
    rw [Graph.app_read, Graph.app_read, Graph.app_read]
    exact (F.app A).map_add x y
  smul A a x := by
    rw [Graph.app_read, Graph.app_read]
    exact (F.app A).map_smul a x

/-- The assembled linear map has the very values read from the graph. -/
theorem natural_app (G : LinearGraph R ι κ) (A : Type u) [CommRing A] [Algebra R A]
    (x : ι → A) : G.natural.app A x = G.graph.app A x := rfl

/-- Simp evaluates a read graph by applying the linear map at the test algebra. -/
@[simp] theorem app_read (F : NaturalLinearMap R ι κ) (A : Type u)
    [CommRing A] [Algebra R A] (x : ι → A) : (read F).graph.app A x = F.app A x :=
  Graph.app_read F.toNaturalMap A x

/-- No linear comparison graph can be the translation accepted as a free operation above. -/
theorem translation_excluded :
    ¬ ∃ F : LinearGraph ℤ (Fin 1) (Fin 1),
      F.graph = Graph.readPolynomial (fun _ => X 0 + 1) := by
  rintro ⟨F, h⟩
  have e : F.graph.app ℤ 0 = 0 := (F.natural.app ℤ).map_zero
  rw [h] at e
  exact Graph.translation_slots.2 ((Graph.graph_iff _ _ _ _).mpr e)

/-- A noninvertible comparison is retained even on the integer line. -/
theorem zero_included :
    ∃ F : LinearGraph ℤ (Fin 1) (Fin 1),
      F.graph.app ℤ 0 = 0 ∧ F.graph.app ℤ 1 = 0 ∧ ¬ Function.Injective (F.graph.app ℤ) := by
  let Z : NaturalLinearMap ℤ (Fin 1) (Fin 1) :=
    { app := fun _ _ _ => 0
      naturality := fun f _ _ => map_zero f }
  have h (x : Fin 1 → ℤ) : (read Z).graph.app ℤ x = 0 := app_read Z ℤ x
  exact ⟨read Z, h 0, h 1, fun hi => zero_ne_one (congrFun
    (hi ((h 0).trans (h 1).symm)) 0)⟩

/-- Simp cancels assembly after reading and leaves the original linear comparison. -/
@[simp] theorem natural_read (F : NaturalLinearMap R ι κ) : (read F).natural = F := by
  apply NaturalLinearMap.ext
  intro A _ _
  exact LinearMap.ext (app_read F A)

/-- Simp cancels reading after assembly and leaves all finite comparison tables. -/
@[simp] theorem read_natural (G : LinearGraph R ι κ) : read G.natural = G :=
  ext (Graph.ext fun A x => app_read _ A x)

/-- Theorem 22.2a(3). The linear comparison clause recovers exactly the linear families. -/
def equiv (R : Type u) [CommRing R] (ι κ : Type u) :
    NaturalLinearMap R ι κ ≃ LinearGraph R ι κ where
  toFun := read
  invFun := natural
  left_inv := natural_read
  right_inv := read_natural

/-- Identity is the diagonal graph with its linearity equations.
Simp projects its underlying graph to the diagonal. -/
@[simps graph] def identity (R : Type u) [CommRing R] (ι : Type u) : LinearGraph R ι ι where
  graph := Graph.identity R ι
  add _ _ _ := by simp only [Graph.app_identity]
  smul _ _ _ := by simp only [Graph.app_identity]

/-- Relational composition of two linear comparisons remains linear.
Simp projects this comparison to the composite of the two graphs. -/
@[simps graph] def comp (F : LinearGraph R ι κ) (G : LinearGraph R κ τ) : LinearGraph R ι τ where
  graph := F.graph.comp G.graph
  add A x y := by simp only [Graph.app_comp, F.add, G.add]
  smul A a x := by simp only [Graph.app_comp, F.smul, G.smul]

/-- Restricting tests preserves the original linear comparison condition.
Simp projects a restricted comparison to its restricted graph. -/
@[simps graph] def change (F : LinearGraph R ι κ) (φ : R →+* S) : LinearGraph S ι κ where
  graph := F.graph.change φ
  add A x y := by
    simp only [Graph.app_change]
    exact F.add (Graph.restrictTest φ A) x y
  smul A a x := by
    simp only [Graph.app_change]
    exact F.smul (Graph.restrictTest φ A) a x

/-- Identity coefficient change fixes every comparison graph. -/
theorem change_id (F : LinearGraph R ι κ) : F.change (RingHom.id R) = F :=
  ext F.graph.change_id

/-- Comparison graphs obey the composition comparison for coefficient restriction. -/
theorem change_comp (F : LinearGraph R ι κ) (φ : R →+* S) (ψ : S →+* T) :
    (F.change φ).change ψ = F.change (ψ.comp φ) :=
  ext (F.graph.change_comp φ ψ)

variable [Fintype ι] [DecidableEq ι]

/-- The full matrix correspondence, with rectangular matrices allowed. -/
def matrices : Matrix κ ι R ≃ LinearGraph R ι κ :=
  matrixEquiv.trans (equiv R ι κ)

/-- Every comparison is represented by its homogeneous linear polynomials. -/
theorem polynomial_eq (F : LinearGraph R ι κ) (i : κ) :
    F.graph.polynomial i = ∑ j, C (extractMatrix F.natural i j) * X j :=
  extract_toNaturalMap F.natural i

/-- Reading the comparison matrix commutes with arbitrary coefficient homomorphisms. -/
theorem matrix_change (F : LinearGraph R ι κ) (φ : R →+* S) (i : κ) (j : ι) :
    extractMatrix (F.change φ).natural i j = φ (extractMatrix F.natural i j) := by
  letI : Algebra R S := Algebra.compHom S φ
  change ((F.graph.change φ).app S (Pi.single j 1)) i = _
  have e := F.graph.app_change φ (CommAlgCat.of S S) (Pi.single j 1)
  exact (congrFun e i).trans (matrix_basis F.natural S j i).symm

end LinearGraph

end

end SHIGURE.Reconstruction.Polynomial
