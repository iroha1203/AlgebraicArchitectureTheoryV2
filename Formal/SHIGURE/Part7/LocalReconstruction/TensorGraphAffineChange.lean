import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphAffine
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingComparisons

/-! # Scalar extension with prescribed ranks and polynomial tests (Theorem 22.2a)

## Implementation notes

Base change acts on the full category of affine realizations. We keep
the scalar map into each ring explicit, so the comparison with the
direct change uses the composite algebra even if another algebra is
available. Whiskering both ways tests the maps of the comparisons in
addition to the underlying functor squares.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorGraphs

open CategoryTheory RealizationFamilies

variable {k R S T : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
    {σ : Signature.{u}} (P : AffineLawPresentation k σ) (n : σ.SortType → ℕ)
    (c : k →+* R) [Algebra R S]

/-- Extend the assembled module at each sort and read the extended operations. -/
def affineChange :
    Affine P n c ⥤ Affine P n ((algebraMap R S).comp c) :=
  ReadingTransport.transport (affineIso P n c) (affineIso P n _)
    (affineBaseChange (S := S) P n c)

/-- Assembly after extension is scalar extension on all models and maps. -/
theorem affineChange_assembly :
    affineChange (S := S) P n c ⋙ (affineIso P n _).inv.toFunctor =
      (affineIso P n c).inv.toFunctor ⋙ affineBaseChange (S := S) P n c :=
  ReadingTransport.assembly (affineIso P n c) (affineIso P n _) _

/-- Every reading commutes with scalar extension in the opposite square. -/
theorem affineChange_reading :
    (affineIso P n c).hom.toFunctor ⋙ affineChange (S := S) P n c =
      affineBaseChange (S := S) P n c ⋙ (affineIso P n _).hom.toFunctor :=
  ReadingTransport.reading (affineIso P n c) (affineIso P n _) _

/-- The actual scalar-unit comparison at the original rank and Laws. -/
def affineChangeUnit : affineChange (S := R) P n c ≅ 𝟭 _ :=
  ReadingTransport.unit (affineIso P n c) (affineScalarUnit P n c)

/-- The assembly of the unit uses the same unitor as the written realization. -/
theorem affineChangeUnit_assembly :
    HEq (Functor.isoWhiskerRight (affineChangeUnit P n c) (affineIso P n c).inv.toFunctor)
      (Functor.isoWhiskerLeft (affineIso P n c).inv.toFunctor (affineScalarUnit P n c)) :=
  ReadingTransport.assembly_compare (affineIso P n c) (affineIso P n c)
    (affineScalarUnit P n c) rfl (ReadingTransport.transport_id (affineIso P n c)).symm

/-- Reading the unit at every realization gives the unit on its local tables. -/
theorem affineChangeUnit_reading :
    HEq (Functor.isoWhiskerLeft (affineIso P n c).hom.toFunctor (affineChangeUnit P n c))
      (Functor.isoWhiskerRight (affineScalarUnit P n c) (affineIso P n c).hom.toFunctor) :=
  ReadingTransport.reading_compare (affineIso P n c) (affineIso P n c)
    (affineScalarUnit P n c) rfl (ReadingTransport.transport_id (affineIso P n c)).symm

variable [Algebra S T]

/-- The two scalar extensions have the composite algebra as their direct target. -/
def affineChangeTower :
    letI : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
    affineChange (S := S) P n c ⋙ affineChange (S := T) P n ((algebraMap R S).comp c) ≅
      affineChange (S := T) P n c :=
  ReadingTransport.composition (affineIso P n c) (affineIso P n ((algebraMap R S).comp c))
    (affineIso P n ((algebraMap S T).comp ((algebraMap R S).comp c)))
    (F := affineBaseChange (S := S) P n c)
    (G := affineBaseChange (S := T) P n ((algebraMap R S).comp c))
    (affineScalarTower (S := S) (T := T) P n c)

/-- The assembly comparison is the scalar tower on the original modules. -/
theorem affineChangeTower_assembly :
    HEq (Functor.isoWhiskerRight (affineChangeTower (S := S) (T := T) P n c)
      (affineIso P n ((algebraMap S T).comp ((algebraMap R S).comp c))).inv.toFunctor)
      (Functor.isoWhiskerLeft (affineIso P n c).inv.toFunctor
        (affineScalarTower (S := S) (T := T) P n c)) :=
  ReadingTransport.assembly_composition (affineIso P n c) (affineIso P n ((algebraMap R S).comp c))
    (affineIso P n ((algebraMap S T).comp ((algebraMap R S).comp c)))
    (F := affineBaseChange (S := S) P n c)
    (G := affineBaseChange (S := T) P n ((algebraMap R S).comp c))
    (affineScalarTower (S := S) (T := T) P n c)

/-- The scalar tower also agrees on every graph read from a realization. -/
theorem affineChangeTower_reading :
    HEq (Functor.isoWhiskerLeft (affineIso P n c).hom.toFunctor
        (affineChangeTower (S := S) (T := T) P n c))
      (Functor.isoWhiskerRight (affineScalarTower (S := S) (T := T) P n c)
        (affineIso P n ((algebraMap S T).comp ((algebraMap R S).comp c))).hom.toFunctor) :=
  ReadingTransport.reading_composition (affineIso P n c) (affineIso P n ((algebraMap R S).comp c))
    (affineIso P n ((algebraMap S T).comp ((algebraMap R S).comp c)))
    (F := affineBaseChange (S := S) P n c)
    (G := affineBaseChange (S := T) P n ((algebraMap R S).comp c))
    (affineScalarTower (S := S) (T := T) P n c)

end SHIGURE.Reconstruction.TensorGraphs
