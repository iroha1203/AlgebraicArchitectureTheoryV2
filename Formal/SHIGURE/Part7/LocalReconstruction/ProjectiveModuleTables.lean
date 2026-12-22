import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveSheafGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialCoefficients
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialComparisons
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphMaps
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphRank
import Formal.SHIGURE.Part2.Schemes.FiniteLocallyFreeExamples

/-! # Polynomial operations on carriers recovered from module tables

## Implementation notes

The input modules in Theorem 22.2a(3) can themselves be assembled from
the addition, zero and scalar tables. Their finite principal cover condition
gives the two projectivity instances used in the point comparison. For an
operation of bounded degree, the symmetric coefficient is then intrinsic.
We recover its value at every original algebra test. For a linear comparison,
the tables on the base, its scalar extensions and the associated sheaf all
give the same map.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations SchemeDescent
  CoefficientDescent
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R]

/-- A finite projective coefficient module gives the required locally free carrier sheaf. -/
theorem sheaf_finite (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M] :
    IsFiniteLocallyFreeModule (sheaf M) :=
  (affineTilde_finiteLocallyFree_iff (R := .of R) M).mpr
    (finiteLocallyFree_iff_finite_projective.mpr ⟨inferInstance, inferInstance⟩)

/-- The independent degree predicate tests all high coefficients on all affine frames
of the test operation recovered from the original algebra values. -/
def Graph.Bounded {M N : ModuleCat.{u} R} [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (G : Graph M N) (d : ℕ) : Prop :=
  (toSheaf G).Bounded d

/-- Bounded algebra-test data correspond to exactly the bounded scheme-test data. -/
def boundedEquiv (M N : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (d : ℕ) :
    {G : Graph M N // G.Bounded d} ≃
      {K : SheafPolynomial.Graph (sheaf M) (sheaf N) // K.Bounded d} :=
  Equiv.subtypeEquiv (graphEquiv M N) (fun _ => Iff.rfl)

/-- The intrinsic symmetric coefficient section determined by all the original algebra tests. -/
def symmetricSections (M N : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (d : ℕ) :
    {G : Graph M N // G.Bounded d} ≃
      (symmetricCoefficientSheaf (sheaf M) (sheaf N) d).val.obj (op ⊤) :=
  (boundedEquiv M N d).trans
    (SheafPolynomial.Graph.sectionEquiv _ _ (sheaf_finite M) (sheaf_finite N) d).symm

/-- Evaluation of the assembled coefficient returns the original graph output on every
test algebra. The affine identifications retain all scalars, including nilpotents. -/
theorem symmetricSections_evaluate {M N : ModuleCat.{u} R}
    [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]
    (d : ℕ) (G : Graph M N) (h : G.Bounded d) (S : Type u) [CommRing S] [Algebra R S]
    (x : S ⊗[R] M) :
    symmetricCoefficientSectionApp (sheaf M) (sheaf N) (sheaf_finite M) (sheaf_finite N) d
      (symmetricSections M N d ⟨G, h⟩) (Spec (.of S)) (affine R S) (spectrumPoints M S x) =
        spectrumPoints N S (G.app S x) := by
  have e := SheafPolynomial.Graph.evaluate_section (sheaf_finite M) (sheaf_finite N)
    d (toSheaf G) h _ (affine R S) (spectrumPoints M S x)
  apply e.trans
  rw [← toTensor_app, toTensor_toSheaf]

section Tables

open ModuleGraphs

variable {A B : Local.{u,u} R} {m n : ℕ}

/-- With the original principal-open rank tests, the natural graph equivalence
is defined directly on modules assembled from primitive tables. -/
def tableEquiv (hA : A.HasRank m) (hB : B.HasRank n) :
    Graph A.assemble B.assemble ≃ SheafPolynomial.Graph (sheaf A.assemble) (sheaf B.assemble) := by
  letI := hA.projective.1
  letI := hA.projective.2
  letI := hB.projective.1
  letI := hB.projective.2
  exact graphEquiv _ _

/-- The same linear comparison can be recovered from the base module tables or
from the natural linear comparison graphs on every algebra test. -/
def linearTables (A B : Local.{u,u} R) : (A ⟶ B) ≃ LinearGraph A.assemble B.assemble :=
  ((Local.fullyFaithful R).homEquiv (X := A) (Y := B)).trans (LinearGraph.equiv _ _)

/-- The associated sheaf retains exactly the same whole arrow set as the linear tables. -/
def comparisonTables (A B : Local.{u,u} R) :
    (A ⟶ B) ≃ SheafPolynomial.Comparison (sheaf A.assemble) (sheaf B.assemble) :=
  ((Local.fullyFaithful R).homEquiv (X := A) (Y := B)).trans
    ((tilde.fullyFaithfulFunctor (R := .of R)).homEquiv.trans
      (SheafPolynomial.Comparison.equiv _ _))

/-- Theorem 22.2a(3). Independently reading the two types of linear tables gives the
same comparison at every original test, with no invertibility assumption. -/
theorem tableEquiv_linear (hA : A.HasRank m) (hB : B.HasRank n) (k : A ⟶ B) :
    tableEquiv hA hB (linearTables A B k).graph = (comparisonTables A B k).points := by
  letI := hA.projective.1
  letI := hA.projective.2
  letI := hB.projective.1
  letI := hB.projective.2
  exact toSheaf_linear (M := A.assemble) (N := B.assemble) ((Local.assembly R).map k)

/-- The intrinsic coefficient equivalence applies to the original graph tables on
every algebra without including any choice of frames in the input. -/
def tableSections (hA : A.HasRank m) (hB : B.HasRank n) (d : ℕ) :
    {G : Graph A.assemble B.assemble // (tableEquiv hA hB G).Bounded d} ≃
      (symmetricCoefficientSheaf (sheaf A.assemble) (sheaf B.assemble) d).val.obj (op ⊤) := by
  letI := hA.projective.1
  letI := hA.projective.2
  letI := hB.projective.1
  letI := hB.projective.2
  exact symmetricSections _ _ d

end Tables

end

end SHIGURE.Reconstruction.ProjectiveTests
