import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveAssignments
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphRank

/-! # Typed polynomial primitives on finite projective carriers

## Implementation notes

Each named operation or quantity first has its own raw algebra-test table.
We obtain its graph on the actual input module by evaluation in global
functions. On spectra this gives precisely the prescribed original outputs.
Consequently all primitive comparison conditions on algebra tests are
equivalent to those on the scheme category. No choice of affine frames or
symmetric-power coefficients occurs in the primitive data.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open scoped TensorProduct

noncomputable section

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] {ι : Type u} {X : Scheme.{u}}

/-- All algebra-test observations of one primitive with its specified input and output sorts. -/
structure Primitive (M : ι → ModuleCat.{u} R) (Γ : List ι) (s : ι) where
  /-- The independent graph tables on the whole typed assignment sets. -/
  table : MapTable (fun A : CommAlgCat.{u} R => Arguments M Γ A) (fun A => A ⊗[R] M s)
  /-- Every algebra map transports the observed singleton values. -/
  naturality {A B : CommAlgCat.{u} R} (f : A →ₐ[R] B) (x : Arguments M Γ A) :
    push (M s) f (table.apply A x) = table.apply B (pushArguments M Γ f x)

namespace Primitive

variable {M N : ι → ModuleCat.{u} R} {Γ : List ι} {s : ι}

/-- Apply the primitive in the original algebra without changing the input types. -/
def app (G : Primitive M Γ s) (S : Type u) [CommRing S] [Algebra R S] :
    Arguments M Γ S → S ⊗[R] M s :=
  G.table.apply (CommAlgCat.of R S)

/-- Equality of all observed values determines the entire primitive. -/
@[ext] theorem ext {G H : Primitive M Γ s}
    (h : ∀ (A : CommAlgCat.{u} R) (x : Arguments M Γ A), G.app A x = H.app A x) : G = H := by
  have e : G.table = H.table := MapTable.ext h
  cases G
  cases H
  cases e
  rfl

/-- Naturality applies to the original scalar extension over every algebra. -/
theorem natural (G : Primitive M Γ s) (f : S →ₐ[R] T) (x : Arguments M Γ S) :
    push (M s) f (G.app S x) = G.app T (pushArguments M Γ f x) :=
  G.naturality (A := CommAlgCat.of R S) (B := CommAlgCat.of R T) f x

variable [∀ t, Module.Finite R (M t)] [∀ t, Module.Projective R (M t)]

/-- The primitive is evaluated on every scheme by using its algebra of functions. -/
def toSheaf (G : Primitive M Γ s) :
    SheafPolynomial.Graph (inputModule M Γ) (sheaf (M s)) :=
  SheafPolynomial.Graph.read
    { app := fun _ g x =>
        pointEquiv g (M s) (G.app (testAlgebra g) ((pointInputs M Γ g).symm x))
      naturality := by
        intro X Y g f x
        obtain ⟨z, rfl⟩ := (pointInputs M Γ g).surjective x
        rw [Equiv.symm_apply_apply, pointEquiv_pullback, pointInputs_pullback,
          Equiv.symm_apply_apply, G.natural] }

/-- The formula on a test scheme holds at every assignment in its global functions. -/
theorem toSheaf_app (G : Primitive M Γ s) (g : X ⟶ Spec (.of R))
    (x : Arguments M Γ (testAlgebra g)) :
    G.toSheaf.app X g (pointInputs M Γ g x) = pointEquiv g (M s) (G.app (testAlgebra g) x) := by
  simp only [toSheaf, SheafPolynomial.Graph.app_read, Equiv.symm_apply_apply]

/-- In particular one recovers the given output over the original algebra. -/
theorem toSheaf_spectrum (G : Primitive M Γ s) (x : Arguments M Γ S) :
    G.toSheaf.app _ (affine R S) (spectrumInputs M Γ S x) =
      spectrumPoints (M s) S (G.app S x) := by
  rw [spectrumInputs_apply, toSheaf_app, spectrumPoints_apply, G.natural]

/-- Restrict the given scheme graph to all affine tests and their typed assignments. -/
def toTensor (G : SheafPolynomial.Graph (inputModule M Γ) (sheaf (M s))) :
    Primitive M Γ s where
  table := MapTable.read fun A x =>
    (spectrumPoints (M s) A).symm (G.app _ (affine R A) (spectrumInputs M Γ A x))
  naturality := by
    intro A B f x
    rw [MapTable.apply_read, MapTable.apply_read]
    apply (spectrumPoints (M s) B).injective
    rw [← spectrumPoints_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ← spectrumInputs_natural]
    exact G.natural.naturality_over (affineMap f) _

/-- Affine restriction is the original value of the given scheme graph. -/
theorem toTensor_app (G : SheafPolynomial.Graph (inputModule M Γ) (sheaf (M s)))
    (x : Arguments M Γ S) :
    spectrumPoints (M s) S ((toTensor G).app S x) =
      G.app _ (affine R S) (spectrumInputs M Γ S x) := by
  rw [app, toTensor, MapTable.apply_read]
  exact (spectrumPoints (M s) S).apply_symm_apply _

/-- Simp cancels conversion through the scheme graph and leaves all algebra tables. -/
@[simp] theorem toTensor_toSheaf (G : Primitive M Γ s) : toTensor G.toSheaf = G := by
  apply ext
  intro A x
  apply (spectrumPoints (M s) A).injective
  rw [toTensor_app, toSheaf_spectrum]

/-- Simp cancels conversion through the algebra tables and leaves the graph on all test schemes. -/
@[simp] theorem toSheaf_toTensor (G : SheafPolynomial.Graph (inputModule M Γ) (sheaf (M s))) :
    (toTensor G).toSheaf = G := by
  apply SheafPolynomial.Graph.ext
  intro Y g x
  obtain ⟨z, rfl⟩ := (pointInputs M Γ g).surjective x
  rw [toSheaf_app, ← spectrumPoints_global g, toTensor_app]
  have e := G.natural.naturality_over (globalPoint g) (spectrumInputs M Γ (testAlgebra g) z)
  rw [spectrumInputs_global] at e
  exact e

/-- Theorem 22.2a(3). Equivalence of typed primitive data for every finite context. -/
def equiv (M : ι → ModuleCat.{u} R) [∀ t, Module.Finite R (M t)]
    [∀ t, Module.Projective R (M t)] (Γ : List ι) (s : ι) :
    Primitive M Γ s ≃ SheafPolynomial.Graph (inputModule M Γ) (sheaf (M s)) :=
  ⟨toSheaf, toTensor, toTensor_toSheaf, toSheaf_toTensor⟩

/-- The equivalence applies directly to the carriers assembled from module graphs
with the original principal-open tests of the specified ranks. -/
def tableEquiv (A : ι → ModuleGraphs.Local.{u,u} R) (rank : ι → ℕ)
    (h : ∀ t, (A t).HasRank (rank t)) (Γ : List ι) (s : ι) :
    Primitive (fun t => (A t).assemble) Γ s ≃
      SheafPolynomial.Graph (inputModule (fun t => (A t).assemble) Γ)
        (sheaf (A s).assemble) := by
  letI : ∀ t, Module.Finite R (A t).assemble := fun t => (h t).projective.1
  letI : ∀ t, Module.Projective R (A t).assemble := fun t => (h t).projective.2
  exact equiv (fun t => (A t).assemble) Γ s

variable [∀ t, Module.Finite R (N t)] [∀ t, Module.Projective R (N t)]

/-- A family of linear maps preserves the typed operation on every algebra iff
it preserves it on every scheme. The source and target ranks may differ. -/
theorem square_iff (G : Primitive M Γ s) (H : Primitive N Γ s) (k : ∀ t, M t ⟶ N t) :
    (∀ (A : CommAlgCat.{u} R) (x : Arguments M Γ A),
      (k s).hom.baseChange A (G.app A x) =
        H.app A (x.map fun t => (k t).hom.baseChange A)) ↔
    ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of R)) (x : ModulePoint (inputModule M Γ) g),
      G.toSheaf.app Y g x ≫ (Scheme.Modules.pullback g).map ((tilde.functor (.of R)).map (k s)) =
        H.toSheaf.app Y g (x ≫ (Scheme.Modules.pullback g).map
          (polynomialInputModuleMap (fun t => (tilde.functor (.of R)).map (k t)) Γ)) := by
  constructor
  · intro h Y g x
    obtain ⟨z, rfl⟩ := (pointInputs M Γ g).surjective x
    rw [toSheaf_app, pointEquiv_map, pointInputs_map, toSheaf_app, h (testAlgebra g)]
  · intro h A x
    have e := h _ (affine R A) (spectrumInputs M Γ A x)
    rw [toSheaf_spectrum, spectrumPoints_map, spectrumInputs_map, toSheaf_spectrum] at e
    exact (spectrumPoints (N s) A).injective e

end Primitive

end

end SHIGURE.Reconstruction.ProjectiveTests
