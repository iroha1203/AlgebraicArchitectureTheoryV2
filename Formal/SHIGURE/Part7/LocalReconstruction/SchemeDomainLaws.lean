import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsFamily
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorLaws
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainOrder

/-! # Reading equations and inclusions on a single scheme model

## Implementation notes

The written tensor and polynomial expressions may use the auxiliary
sorts and the value maps. Their test keeps the original coefficients
on affine opens. Each additional pair of slots is tested by membership
on all opens, using the same table. Restricting the inverse functors
to these two families retains every linear comparison of the models.
-/

noncomputable section
universe u v w

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open SHIGURE.TensorDomains (expanded)

variable {X : Scheme.{u}} {k : Type u} [CommRing k] {σ : Signature.{u}} {I : Type w}
  (P : AffineLawPresentation k (expanded σ)) (L : I → DomainLaws.Clause σ)
  (b : X ⟶ Spec (CommRingCat.of k))

/-- The local tests include the two independent kinds of Law in Setting 10.1. -/
def conditions : ObjectProperty (Tables X σ) :=
  fun A => TensorTables.Laws P b A.obj ∧ ∀ i, TestsInclusion A.obj (L i)

/-- Simultaneous detection of all the written Laws in the native model. -/
theorem conditions_iff (A : Tables X σ) :
    conditions P L b A ↔ DomainLaws.laws P L b ((assembly X σ).obj A) :=
  and_congr (TensorTables.laws_iff P b A.obj) (forall_congr' fun i => testsInclusion_iff A (L i))

/-- Detection also agrees with the original faithfully flat cover test of
Theorem 10.3, without a chosen collection of lifts on the overlaps. -/
theorem conditions_iff_cover (A : Tables X σ) (U : FppfCover.{u,v} X) :
    conditions P L b A ↔ DomainLaws.localLaws P L b U
      ((DomainCover.comparison σ U).obj ((assembly X σ).obj A)) :=
  (conditions_iff P L b A).trans (DomainLaws.laws_iff P L b U _)

/-- The tables satisfying all the specified Laws. -/
abbrev Models := (conditions P L b).FullSubcategory

/-- The original models of Part 4 with both families of Laws imposed. -/
abbrev Realizations := (DomainLaws.laws P L b).FullSubcategory

/-- Assemble a law-abiding local diagram. -/
def modelAssembly : Models P L b ⥤ Realizations P L b :=
  ReadingFunctor.restrict (A := assembly X σ) (P := conditions P L b)
    (Q := DomainLaws.laws P L b) (conditions_iff P L b)

/-- Theorem 22.2a(1) for equations together with specified inclusion Laws. -/
def modelIso : Cat.of (Realizations P L b) ≅ Cat.of (Models P L b) :=
  ReadingFunctor.restrictIso (A := assembly X σ) (P := conditions P L b)
    (Q := DomainLaws.laws P L b) (conditions_iff P L b) (reading X σ).obj
    (Functor.congr_obj (reading_assembly X σ)) (fullyFaithful X σ)
    (Functor.congr_obj (assembly_reading X σ))

/-- Read all the original slots of a realization and its structure maps. -/
def modelReading : Realizations P L b ⥤ Models P L b := (modelIso P L b).hom.toFunctor

/-- The Law tests leave the underlying graph data unchanged. -/
theorem modelReading_obj (A : Realizations P L b) :
    ((modelReading P L b).obj A).obj = (reading X σ).obj A.obj :=
  ReadingFunctor.restrictIso_hom_obj (A := assembly X σ) (P := conditions P L b)
    (Q := DomainLaws.laws P L b) (conditions_iff P L b) (reading X σ).obj
    (Functor.congr_obj (reading_assembly X σ)) (fullyFaithful X σ)
    (Functor.congr_obj (assembly_reading X σ)) A

/-- Assembly recovers all realizations and all their arrows. -/
theorem modelReading_assembly : modelReading P L b ⋙ modelAssembly P L b = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (modelIso P L b).hom_inv_id

/-- Reading after assembly recovers the local models and all their arrows. -/
theorem modelAssembly_reading : modelAssembly P L b ⋙ modelReading P L b = 𝟭 _ :=
  ReadingFunctor.restrictIso_assembly_reading (A := assembly X σ) (P := conditions P L b)
    (Q := DomainLaws.laws P L b) (conditions_iff P L b) (reading X σ).obj
    (Functor.congr_obj (reading_assembly X σ)) (fullyFaithful X σ)
    (Functor.congr_obj (assembly_reading X σ))

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
