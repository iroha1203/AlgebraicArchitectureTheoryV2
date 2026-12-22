import Formal.SHIGURE.Part7.LocalReconstruction.ProjectivePrimitives
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphMaps
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LocallyFreePolynomialModels
import Formal.SHIGURE.Part2.Schemes.ConstantRankExamples

/-! # Primitive polynomial model tables on finite projective modules

## Implementation notes

First assemble each of the given module tables. The original algebra-test
data on the scalar extensions are checked directly against every Law.
Comparison with the assembled sheaf structure uses the actual tensor
point isomorphisms. In one direction use the algebra of all functions of
a scheme test. In the other direction use the spectrum of the given algebra.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory PolynomialRealizations SchemeDescent ModuleGraphs
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R] {σ : Signature.{u}} {T : Theory.{u}}

/-- Data before imposing any Law, with one typed table for each named primitive. -/
structure Data (R : Type u) [CommRing R] (σ : Signature.{u}) where
  /-- The prescribed rank of each carrier. -/
  rank : σ.SortType → ℕ
  /-- Original local addition, zero and scalar graphs for each sort. -/
  modules : σ.SortType → Local.{u,u} R
  /-- A finite free principal cover exists for each rank label. -/
  carrierRank (s) : (modules s).HasRank (rank s)
  /-- Every named operation is observed at all scalar algebras. -/
  total (f : σ.Total) : Primitive (fun t => (modules t).assemble)
    (σ.totalArity f).inputs (σ.totalArity f).output
  /-- All named quantities are retained with their original types. -/
  quantity (q : σ.Quantity) : Primitive (fun t => (modules t).assemble)
    (σ.quantityArity q).inputs (σ.quantityArity q).output

namespace Data

variable (G : Data R σ)

/-- The modules recovered from the base graph tables. -/
abbrev carrier (s : σ.SortType) : ModuleCat.{u} R := (G.modules s).assemble

/-- The prescribed free charts ensure finiteness. -/
instance finite (s : σ.SortType) : Module.Finite R (G.carrier s) :=
  (G.carrierRank s).projective.1

/-- The prescribed free charts ensure projectivity. -/
instance projective (s : σ.SortType) : Module.Projective R (G.carrier s) :=
  (G.carrierRank s).projective.2

/-- Assembly on the actual associated sheaves uses each primitive table separately. -/
def assemble : SheafPolynomialStructure (Spec (.of R)) σ where
  carrier s := sheaf (G.carrier s)
  total f := (Primitive.toSheaf (M := G.carrier) (G.total f)).natural
  quantity q := (Primitive.toSheaf (M := G.carrier) (G.quantity q)).natural

/-- At the given coefficient modules, rereading all primitive declarations after assembly
restores every finite part of the original tables by equality. -/
theorem recover_original :
    (∀ s, Local.read (G.carrier s) = G.modules s) ∧
    (∀ f, Primitive.toTensor (M := G.carrier) (Γ := (σ.totalArity f).inputs)
      (s := (σ.totalArity f).output) (SheafPolynomial.Graph.read (G.assemble.total f)) =
        G.total f) ∧
    (∀ q, Primitive.toTensor (M := G.carrier) (Γ := (σ.quantityArity q).inputs)
      (s := (σ.quantityArity q).output) (SheafPolynomial.Graph.read (G.assemble.quantity q)) =
        G.quantity q) := by
  refine ⟨fun s => Local.read_assemble (G.modules s), ?_, ?_⟩
  · intro f
    simp only [assemble, SheafPolynomial.Graph.read_natural, Primitive.toTensor_toSheaf]
  · intro q
    simp only [assemble, SheafPolynomial.Graph.read_natural, Primitive.toTensor_toSheaf]

/-- The original labels are exactly the actual ranks on the affine spectrum. -/
theorem assemble_rank (s : σ.SortType) :
    IsFiniteLocallyFreeOfRank (G.assemble.carrier s) (G.rank s) :=
  (affineTilde_finiteLocallyFreeOfRank_iff (R := .of R) (G.carrier s) _).mpr
    (((G.modules s).hasRank_iff _).mp (G.carrierRank s))

variable [IsEmpty σ.Rel] [IsEmpty σ.Partial]

/-- The direct interpretation on the scalar extensions uses the supplied functions. -/
def evaluate (S : Type u) [CommRing S] [Algebra R S] : Structure σ where
  carrier s := S ⊗[R] G.carrier s
  total f := (G.total f).app S
  quantity q := (G.quantity q).app S
  relation r := isEmptyElim r
  partialDomain p := isEmptyElim p
  partialValue p := isEmptyElim p

/-- Scalar extension to the global functions gives a semantic comparison at every scheme. -/
def testMap (X : Scheme.{u}) (g : X ⟶ Spec (.of R)) :
    StructureMap (G.evaluate (testAlgebra g)) (G.assemble.toStructure X g) where
  onSort s := pointEquiv g (G.carrier s)
  total_comm f x := (Primitive.toSheaf_app (M := G.carrier) (G.total f) g x).symm
  quantity_comm q x := (Primitive.toSheaf_app (M := G.carrier) (G.quantity q) g x).symm
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- The comparison over the global functions of an arbitrary test is invertible. -/
def testIso (X : Scheme.{u}) (g : X ⟶ Spec (.of R)) :
    G.evaluate (testAlgebra g) ≅ G.assemble.toStructure X g :=
  (G.testMap X g).iso_of_bijective_reflects
    (fun s => (pointEquiv g (G.carrier s)).bijective)
    (fun r => isEmptyElim r) (fun p => isEmptyElim p)

/-- The original algebra-valued readings give the entire Part 1 structure on its spectrum. -/
def spectrumMap (S : Type u) [CommRing S] [Algebra R S] :
    StructureMap (G.evaluate S) (G.assemble.toStructure _ (affine R S)) where
  onSort s := spectrumPoints (G.carrier s) S
  total_comm f x := (Primitive.toSheaf_spectrum (M := G.carrier) (G.total f) x).symm
  quantity_comm q x := (Primitive.toSheaf_spectrum (M := G.carrier) (G.quantity q) x).symm
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- This semantic isomorphism uses the tensor products of the original test algebra. -/
def spectrumIso (S : Type u) [CommRing S] [Algebra R S] :
    G.evaluate S ≅ G.assemble.toStructure _ (affine R S) :=
  (G.spectrumMap S).iso_of_bijective_reflects
    (fun s => (spectrumPoints (G.carrier s) S).bijective)
    (fun r => isEmptyElim r) (fun p => isEmptyElim p)

end Data

variable [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- The original algebra tests and all scheme tests give equivalent Law conditions. -/
theorem Data.laws_iff (G : Data R T.signature) :
    (∀ S : CommAlgCat.{u} R, T.Holds (G.evaluate S)) ↔
      ∀ (X : Scheme.{u}) (g : X ⟶ Spec (.of R)), T.Holds (G.assemble.toStructure X g) := by
  constructor
  · intro h X g l
    exact Structure.law_holds_of_iso (G.testIso X g) (h (testAlgebra g) l)
  · intro h S l
    exact Structure.law_holds_of_iso (G.spectrumIso S).symm (h _ (affine R S) l)

/-- Local model objects are exactly the independently valid primitive and module graphs. -/
structure ModelTable (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] where
  /-- The primitive graph tables, including the carrier conditions. -/
  data : Data R T.signature
  /-- The Law constraints are checked on the original typed tuples at every algebra. -/
  laws (S : CommAlgCat.{u} R) : T.Holds (data.evaluate S)

namespace ModelTable

/-- A direct Part 1 model over the original test algebra. -/
def evaluate (G : ModelTable R T) (S : Type u) [CommRing S] [Algebra R S] : Model T :=
  ⟨G.data.evaluate S, G.laws (CommAlgCat.of R S)⟩

/-- Assembly targets the actual locally free model category of Part 3. -/
def assemble (G : ModelTable R T) : LocallyFreePolynomialModels (Spec (.of R)) T :=
  ⟨G.data.rank, G.data.assemble, G.data.assemble_rank, (G.data.laws_iff (T := T)).mp G.laws⟩

/-- The object comparison after Part 1 evaluation preserves the complete Law-carrying model. -/
def spectrumIso (G : ModelTable R T) (S : Type u) [CommRing S] [Algebra R S] :
    G.evaluate S ≅ G.assemble.toModel _ (affine R S) :=
  ObjectProperty.isoMk _ (G.data.spectrumIso S)

end ModelTable

end

end SHIGURE.Reconstruction.ProjectiveTests
