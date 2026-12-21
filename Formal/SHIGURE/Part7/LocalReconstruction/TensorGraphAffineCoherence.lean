import Formal.SHIGURE.Part2.Tensor.CoefficientPoints
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphAffineChange

/-! # The unit and the three-map law at prescribed ranks (Theorem 22.2a)

## Implementation notes

The full affine realization category carries the specified ranks and
polynomial tests as properties. Thus its forgetful functor into tensor
structures reflects equalities of maps. Transporting the resulting
component equalities tests the composite natural transformations on tables.
Explicit ring homomorphisms supply the algebra structures for the direct
and iterated changes, including for a non-flat homomorphism.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorGraphs

open CategoryTheory RealizationFamilies TensorRealization

variable {k R S T U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    {σ : Signature.{u}} (P : AffineLawPresentation k σ) (n : σ.SortType → ℕ)
    (c : k →+* R) (f : R →+* S) (g : S →+* T) (h : T →+* U)

/-- On the specified-rank tables the original ring can be omitted at the first step. -/
theorem affineChangeTower_leftUnit :
    letI := f.toAlgebra
    (affineChangeTower (S := R) (T := S) P n c).hom =
      Functor.whiskerRight (affineChangeUnit P n c).hom (affineChange (S := S) P n c) ≫
        (Functor.leftUnitor (affineChange (S := S) P n c)).hom := by
  letI := f.toAlgebra
  apply (ReadingTransport.unit_first (affineIso P n c) (affineIso P n (f.comp c))
    (F := affineBaseChange (S := S) P n c) (affineScalarUnit P n c)
    (affineScalarTower (S := R) (T := S) P n c)).mpr
  intro X
  apply ObjectProperty.hom_ext
  exact structureScalarTower_leftUnit (k := R) (R := S) X.obj

/-- Extending a second time along the identity gives the unit at the new table. -/
theorem affineChangeTower_rightUnit :
    letI := f.toAlgebra
    (affineChangeTower (S := S) (T := S) P n c).hom =
      Functor.whiskerLeft (affineChange (S := S) P n c) (affineChangeUnit P n (f.comp c)).hom ≫
        (Functor.rightUnitor (affineChange (S := S) P n c)).hom := by
  letI := f.toAlgebra
  apply (ReadingTransport.unit_second (affineIso P n c) (affineIso P n (f.comp c))
    (F := affineBaseChange (S := S) P n c) (affineScalarUnit P n (f.comp c))
    (affineScalarTower (S := S) (T := S) P n c)).mpr
  intro X
  apply ObjectProperty.hom_ext
  exact structureScalarTower_rightUnit (k := R) (R := S) X.obj

/-- Combining three arbitrary coefficient maps in either order gives the
same comparison of affine tables at the prescribed ranks. -/
theorem affineChangeTower_assoc :
    letI := f.toAlgebra
    letI := g.toAlgebra
    letI := h.toAlgebra
    letI := (g.comp f).toAlgebra
    letI := (h.comp g).toAlgebra
    Functor.whiskerRight (affineChangeTower (S := S) (T := T) P n c).hom
        (affineChange (S := U) P n (g.comp (f.comp c))) ≫
      (affineChangeTower (S := T) (T := U) P n c).hom =
      (Functor.associator (affineChange (S := S) P n c) (affineChange (S := T) P n (f.comp c))
        (affineChange (S := U) P n (g.comp (f.comp c)))).hom ≫
          Functor.whiskerLeft (affineChange (S := S) P n c)
            (affineChangeTower (S := T) (T := U) P n (f.comp c)).hom ≫
          (affineChangeTower (S := S) (T := U) P n c).hom := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := h.toAlgebra
  letI := (g.comp f).toAlgebra
  letI := (h.comp g).toAlgebra
  letI := (h.comp (g.comp f)).toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower S T U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  apply (ReadingTransport.tower_three (affineIso P n c) (affineIso P n (f.comp c))
    (affineIso P n (g.comp (f.comp c))) (affineIso P n (h.comp (g.comp (f.comp c))))
    (F := affineBaseChange (S := S) P n c)
    (G := affineBaseChange (S := T) P n (f.comp c))
    (H := affineBaseChange (S := U) P n (g.comp (f.comp c)))
    (P := affineBaseChange (S := T) P n c)
    (Q := affineBaseChange (S := U) P n (f.comp c))
    (T := affineBaseChange (S := U) P n c)
    (affineScalarTower (S := S) (T := T) P n c)
    (affineScalarTower (S := T) (T := U) P n c)
    (affineScalarTower (S := T) (T := U) P n (f.comp c))
    (affineScalarTower (S := S) (T := U) P n c)).mpr
  intro X
  apply ObjectProperty.hom_ext
  exact structureScalarTower_three (k := R) (R := S) (S := T) (T := U) X.obj

end SHIGURE.Reconstruction.TensorGraphs
