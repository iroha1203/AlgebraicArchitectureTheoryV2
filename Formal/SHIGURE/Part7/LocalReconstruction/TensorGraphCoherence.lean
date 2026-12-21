import Formal.SHIGURE.Part7.LocalReconstruction.ReadingCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphTransport

/-! # Coherence on the local tensor models of Theorem 22.2a

## Implementation notes

Coefficient changes transport the operations, quantities and written
equations of a fixed presentation. The equality of two routes around a
diagram of comparisons must hold as an equality of natural transformations
on the graph category. We reflect it to component equations in the native
category. Forgetting the property of satisfying the Laws is faithful, so
the calculations for actual tensor structures in Part 2 apply at each model.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.TensorGraphs

open CategoryTheory SemanticChanges.TensorTheory TensorRealization

variable {k : Type u} [CommRing k] (P : Presentation k)
  {A B C D : CommAlgCat.{u} k}

/-- A first trivial change may be removed on the original tables before extension. -/
theorem changeTower_leftUnit (f : A ⟶ B) :
    (changeTower P (𝟙 A) f).hom =
      Functor.whiskerRight (changeUnit P A).hom (change P f) ≫
        (Functor.leftUnitor (change P f)).hom := by
  apply (ReadingTransport.unit_first (modelIso P A) (modelIso P B)
    (F := coefficientChange P f) (modelScalarUnit P A) (modelScalarTower P (𝟙 A) f)).mpr
  intro X
  letI : Algebra A B := f.hom.toRingHom.toAlgebra
  apply ObjectProperty.hom_ext
  exact structureScalarTower_leftUnit (k := A) (R := B) X.obj

/-- A last trivial change may be removed on the extended tables. -/
theorem changeTower_rightUnit (f : A ⟶ B) :
    (changeTower P f (𝟙 B)).hom =
      Functor.whiskerLeft (change P f) (changeUnit P B).hom ≫
        (Functor.rightUnitor (change P f)).hom := by
  apply (ReadingTransport.unit_second (modelIso P A) (modelIso P B)
    (F := coefficientChange P f) (modelScalarUnit P B) (modelScalarTower P f (𝟙 B))).mpr
  intro X
  letI : Algebra A B := f.hom.toRingHom.toAlgebra
  apply ObjectProperty.hom_ext
  exact structureScalarTower_rightUnit (k := A) (R := B) X.obj

/-- Every graph comparison in a three-stage extension agrees with the other bracketing. -/
theorem changeTower_assoc (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
    Functor.whiskerRight (changeTower P f g).hom (change P h) ≫
        (changeTower P (f ≫ g) h).hom =
      (Functor.associator (change P f) (change P g) (change P h)).hom ≫
        Functor.whiskerLeft (change P f) (changeTower P g h).hom ≫
          (changeTower P f (g ≫ h)).hom := by
  apply (ReadingTransport.tower_three (modelIso P A) (modelIso P B)
    (modelIso P C) (modelIso P D) (F := coefficientChange P f)
    (G := coefficientChange P g) (H := coefficientChange P h)
    (P := coefficientChange P (f ≫ g)) (Q := coefficientChange P (g ≫ h))
    (T := coefficientChange P ((f ≫ g) ≫ h))
    (modelScalarTower P f g) (modelScalarTower P (f ≫ g) h)
    (modelScalarTower P g h) (modelScalarTower P f (g ≫ h))).mpr
  intro X
  letI : Algebra A B := f.hom.toRingHom.toAlgebra
  letI : Algebra B C := g.hom.toRingHom.toAlgebra
  letI : Algebra C D := h.hom.toRingHom.toAlgebra
  letI : Algebra A C := (f ≫ g).hom.toRingHom.toAlgebra
  letI : Algebra B D := (g ≫ h).hom.toRingHom.toAlgebra
  letI : Algebra A D := ((f ≫ g) ≫ h).hom.toRingHom.toAlgebra
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower B C D := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower A C D := IsScalarTower.of_algebraMap_eq' rfl
  apply ObjectProperty.hom_ext
  exact structureScalarTower_three (k := A) (R := B) (S := C) (T := D) X.obj

end SHIGURE.Reconstruction.TensorGraphs
