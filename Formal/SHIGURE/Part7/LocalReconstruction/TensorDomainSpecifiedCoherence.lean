import Formal.SHIGURE.Part7.LocalReconstruction.ReadingCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainSpecified

/-! # Coherence of the specified-domain coefficient functors

## Implementation notes

For Theorem 22.2a(1) use the actual algebra morphisms of Chapter 7.
Its specified-domain mode preserves every partial-domain inclusion
at all algebras, while relations are transported to their images.
Consequently a proof assuming split relation inclusions would exclude
some objects. Instead, compare transformations by their native
components and use the scalar identities on each carrier. Extensionality
for the full diagram arrows retains both the domain and value squares.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.SpecifiedTables

open CategoryTheory SemanticChanges.TensorTheory TensorRealization

variable {k : Type u} [CommRing k] (P : Specified.Presentation k)
  {R S T U : CommAlgCat.{u} k} (f : R ⟶ S)

/-- An initial identity of coefficient algebras acts by scalar change of the unit. -/
theorem unit_first :
    (tower P (𝟙 R) f).hom =
      Functor.whiskerRight (unit P R).hom (change P f) ≫
        (Functor.leftUnitor (change P f)).hom := by
  apply (ReadingTransport.unit_first (modelIso P R) (modelIso P S)
    (F := Specified.coefficientChange P f) (Specified.scalarUnit P R)
    (Specified.scalarTower P (𝟙 R) f)).mpr
  letI : Algebra R S := f.hom.toRingHom.toAlgebra
  intro A
  exact ObjectProperty.hom_ext _ (TensorDomainStructure.hom_ext fun s =>
    congrFun (congrArg TensorStructure.Hom.onSort
      (structureScalarTower_leftUnit (k := R) (R := S) A.obj.toTensorStructure)) s)

/-- A final identity acts by the unit at the changed table. -/
theorem unit_second :
    (tower P f (𝟙 S)).hom =
      Functor.whiskerLeft (change P f) (unit P S).hom ≫
        (Functor.rightUnitor (change P f)).hom := by
  apply (ReadingTransport.unit_second (modelIso P R) (modelIso P S)
    (F := Specified.coefficientChange P f) (Specified.scalarUnit P S)
    (Specified.scalarTower P f (𝟙 S))).mpr
  letI : Algebra R S := f.hom.toRingHom.toAlgebra
  intro A
  exact ObjectProperty.hom_ext _ (TensorDomainStructure.hom_ext fun s =>
    congrFun (congrArg TensorStructure.Hom.onSort
      (structureScalarTower_rightUnit (k := R) (R := S) A.obj.toTensorStructure)) s)

/-- The two ways to compare three successive changes with direct extension
agree in the full category of specified-domain tables. -/
theorem tower_three (g : S ⟶ T) (h : T ⟶ U) :
    Functor.whiskerRight (tower P f g).hom (change P h) ≫ (tower P (f ≫ g) h).hom =
      (Functor.associator (change P f) (change P g) (change P h)).hom ≫
        Functor.whiskerLeft (change P f) (tower P g h).hom ≫ (tower P f (g ≫ h)).hom := by
  apply (ReadingTransport.tower_three (modelIso P R) (modelIso P S)
    (modelIso P T) (modelIso P U)
    (F := Specified.coefficientChange P f) (G := Specified.coefficientChange P g)
    (H := Specified.coefficientChange P h) (P := Specified.coefficientChange P (f ≫ g))
    (Q := Specified.coefficientChange P (g ≫ h)) (T := Specified.coefficientChange P (f ≫ g ≫ h))
    (Specified.scalarTower P f g) (Specified.scalarTower P (f ≫ g) h)
    (Specified.scalarTower P g h) (Specified.scalarTower P f (g ≫ h))).mpr
  letI : Algebra R S := f.hom.toRingHom.toAlgebra
  letI : Algebra S T := g.hom.toRingHom.toAlgebra
  letI : Algebra T U := h.hom.toRingHom.toAlgebra
  letI : Algebra R T := (f ≫ g).hom.toRingHom.toAlgebra
  letI : Algebra S U := (g ≫ h).hom.toRingHom.toAlgebra
  letI : Algebra R U := (f ≫ g ≫ h).hom.toRingHom.toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower S T U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' rfl
  intro A
  exact ObjectProperty.hom_ext _ (TensorDomainStructure.hom_ext fun s =>
    congrFun (congrArg TensorStructure.Hom.onSort
      (structureScalarTower_three (k := R) (R := S) (S := T) (T := U) A.obj.toTensorStructure)) s)

end SHIGURE.Reconstruction.TensorDomains.SpecifiedTables
