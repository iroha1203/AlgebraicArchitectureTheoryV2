import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphModels
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphRank
import Formal.SHIGURE.Part2.Families.AffineRealizations

/-! # Locally free tensor tables and affine tests (Theorem 22.2a)

## Implementation notes

Each carrier has a finite principal cover of the prescribed rank, with
no stored frame. For polynomial equations we extend the operations
recovered from the individual graphs to each test algebra and compare
the two outputs on each input. Checking polynomial equations just at
the coefficient ring could miss a failure after extension of scalars.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorGraphs

open CategoryTheory RealizationFamilies TensorRealization

variable {k R : Type u} [CommRing k] [CommRing R] {σ : Signature.{u}}
    (P : AffineLawPresentation k σ) (rank : σ.SortType → ℕ) (c : k →+* R)

/-- The chart test, tensor tests, and evaluation of each polynomial equation over every algebra. -/
def affineTests : ObjectProperty (Object R σ) := fun A =>
  (∀ s, (A.carrier s).HasRank (rank s)) ∧
  (∀ i, A.Satisfies ((P.tensorLaw i).mapScalars c)) ∧
  (∀ i (S : Type u) [CommRing S] [Algebra R S]
    (x : ∀ j : TensorPosition (P.inputs i), (extendStructure R S A.assemble).carrier j.1),
    (P.polynomialLaw i).left.eval ((algebraMap R S).comp c) (extendStructure R S A.assemble) x =
      (P.polynomialLaw i).right.eval ((algebraMap R S).comp c) (extendStructure R S A.assemble) x)

/-- Affine tables with arbitrary, possibly singular, structure-preserving maps. -/
abbrev Affine := (affineTests P rank c).FullSubcategory

/-- A cover by free charts of the correct rank recovers exactly the affine conditions. -/
theorem affineTests_iff (A : Object R σ) :
    affineTests P rank c A ↔ affineProperty P rank c A.assemble := by
  constructor
  · rintro ⟨h, ht, hp⟩
    have g := fun s => ((A.carrier s).hasRank_iff _).mp (h s)
    exact ⟨fun s => (g s).1, fun s => (g s).2, fun i => (A.satisfies_iff _).mp (ht i), hp⟩
  · rintro ⟨hl, hr, ht, hp⟩
    exact ⟨fun s => ((A.carrier s).hasRank_iff _).mpr ⟨hl s, hr s⟩,
      fun i => (A.satisfies_iff _).mpr (ht i), hp⟩

/-- The category isomorphism with the full family of written affine realizations. -/
def affineIso : Cat.of (AffineRealization P rank c) ≅ Cat.of (Affine P rank c) :=
  ReadingFunctor.restrictIso (A := Object.assembly R σ) (P := affineTests P rank c)
    (Q := affineProperty P rank c) (affineTests_iff P rank c) Object.read Object.assemble_read
    (Object.fullyFaithful R σ) Object.read_assemble

/-- Recover the operation graphs and carrier data of the actual model. -/
theorem affineIso_obj (X : AffineRealization P rank c) :
    ((affineIso P rank c).hom.toFunctor.obj X).obj = Object.read X.obj := rfl

/-- On each sort and element the assembly map reads the comparison graph. -/
theorem affineIso_apply {X Y : Affine P rank c} (f : X ⟶ Y)
    (s : σ.SortType) (x : (X.obj.carrier s).carrier) :
    ((affineIso P rank c).inv.toFunctor.map f).hom.onSort s x =
      FunctionGraph.value (f.hom.onSort s).val x := rfl

end SHIGURE.Reconstruction.TensorGraphs
