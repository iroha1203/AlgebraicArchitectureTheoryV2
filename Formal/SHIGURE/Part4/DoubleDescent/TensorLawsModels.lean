import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsRestriction

/-! # Written tensor Laws on quasi-coherent structures of Setting 10.1 -/

noncomputable section
namespace SHIGURE.TensorLaws
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorCover
universe u v
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
  (P : AffineLawPresentation k sig) {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k))
  (U : FppfCover.{u,v} X)

/-- Impose all written Laws on the given coefficient scheme. -/
def laws : ObjectProperty (QuasiCoherentSchemeTensorStructure X sig) :=
  fun A => SatisfiesSchemeLaws P b A.obj

/-- Impose the same Laws with the actual local structure maps. -/
def localLaws : ObjectProperty (CoeffPairs.Data (models sig) U.f) :=
  fun D => ∀ i, laws P (U.f i ≫ b) (D.obj i)

/-- Satisfying the Laws is equivalent to satisfying them on all pieces. -/
theorem laws_iff (A : QuasiCoherentSchemeTensorStructure X sig) :
    laws P b A ↔ localLaws P b U ((CoeffPairs.comparison (models sig) U.f).obj A) :=
  ⟨fun h i => SatisfiesSchemeLaws.pullback (A := A) h (U.f i),
    satisfiesSchemeLaws_of_fppf P U b A⟩

/-- The comparison of Definition 10.2 restricted to the written Laws. -/
def comparison :
    (laws P b).FullSubcategory ⥤ (localLaws P b U).FullSubcategory :=
  restrict (CoeffPairs.comparison (models sig) U.f) _ _ (laws_iff P b U)

end SHIGURE.TensorLaws
