import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsMaps
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainEntries
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainModels

/-! # Reconstructing the submodule presentations of Setting 10.1

## Implementation notes

The local objects are the full subcategory tested by the two section
conditions. Reading and assembly restrict along the equivalence of the
two tests. At fixed endpoints the additional auxiliary maps are recovered
uniquely, as witnessed by the bijection with the original linear arrows
of Part 4. Thus no isomorphism of carriers is required of a comparison.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory
open SHIGURE.TensorDomains (expanded LinearArrow)

variable (X : Scheme.{u}) (σ : Signature.{u})

/-- Local diagrams for relations and partial operations on all opens. -/
abbrev Tables := (tests X σ).FullSubcategory

/-- Assemble a tensor table satisfying the two section tests into a
presentation by actual monomorphisms and their linear value maps. -/
def assembly : Tables X σ ⥤ SHIGURE.TensorDomains.Model X σ :=
  ReadingFunctor.restrict (A := TensorTables.assembly X (expanded σ))
    (P := tests X σ) (Q := SHIGURE.TensorDomains.valid σ X) tests_iff

/-- All the graph comparisons are recovered from the model maps. -/
def fullyFaithful : (assembly X σ).FullyFaithful :=
  ReadingFunctor.restrictFullyFaithful (A := TensorTables.assembly X (expanded σ))
    (P := tests X σ) (Q := SHIGURE.TensorDomains.valid σ X) tests_iff
    (TensorTables.fullyFaithful X (expanded σ))

/-- Theorem 22.2a(1) with arbitrary quasi-coherent relation and domain modules. -/
def categoryIso : Cat.of (SHIGURE.TensorDomains.Model X σ) ≅ Cat.of (Tables X σ) :=
  ReadingFunctor.restrictIso (A := TensorTables.assembly X (expanded σ))
    (P := tests X σ) (Q := SHIGURE.TensorDomains.valid σ X) tests_iff TensorTables.read
    TensorTables.assemble_read (TensorTables.fullyFaithful X (expanded σ)) TensorTables.read_assemble

/-- Read every open of the expanded signature and its comparison maps. -/
def reading : SHIGURE.TensorDomains.Model X σ ⥤ Tables X σ := (categoryIso X σ).hom.toFunctor

/-- The carrier and primitive tables coincide with the individual section readings. -/
theorem reading_obj (A : SHIGURE.TensorDomains.Model X σ) : ((reading X σ).obj A).obj = TensorTables.read A.obj :=
  ReadingFunctor.restrictIso_hom_obj (A := TensorTables.assembly X (expanded σ))
    (P := tests X σ) (Q := SHIGURE.TensorDomains.valid σ X) tests_iff TensorTables.read
    TensorTables.assemble_read (TensorTables.fullyFaithful X (expanded σ)) TensorTables.read_assemble A

/-- The original sheaves and morphisms are returned unchanged. -/
theorem reading_assembly : reading X σ ⋙ assembly X σ = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (categoryIso X σ).hom_inv_id

/-- Re-reading recovers all the starting graphs, including every arrow. -/
theorem assembly_reading : assembly X σ ⋙ reading X σ = 𝟭 _ :=
  ReadingFunctor.restrictIso_assembly_reading (A := TensorTables.assembly X (expanded σ))
    (P := tests X σ) (Q := SHIGURE.TensorDomains.valid σ X) tests_iff TensorTables.read
    TensorTables.assemble_read (TensorTables.fullyFaithful X (expanded σ)) TensorTables.read_assemble

variable {X σ}

/-- At fixed endpoints the extra maps between ambient presentations
are uniquely determined by the original linear data of Setting 10.1. -/
def linearEquiv (A B : Tables X σ) :
    (A ⟶ B) ≃ LinearArrow ((assembly X σ).obj A) ((assembly X σ).obj B) :=
  ((fullyFaithful X σ).homEquiv (X := A) (Y := B)).trans (SHIGURE.TensorDomains.homEquiv _ _)

/-- The comparison of the original carriers is the assembled graph map
at the original sort. -/
theorem linearEquiv_onSort {A B : Tables X σ} (f : A ⟶ B) (s : σ.SortType) :
    (linearEquiv A B f).base.hom.onSort s =
      (ModuleSheaf.assembly X).map (f.hom.onSort (.inl s)) := rfl

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
