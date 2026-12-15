import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleForms

/-! # Natural maps in the sequence of differentials of a tower (C.1)

The two maps for the third comparison in C.1 are natural on all augmented towers.
Applying them to a simplicial tower gives maps compatible with faces and degeneracies.
The polynomial hypothesis enters only when proving injectivity of the first map.
-/

noncomputable section
namespace SHIGURE.Transitivity.Tower
open CategoryTheory
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- First map of C.1 at each stage, induced by the structure map of the tower.
The composite augmentation supplies the coefficients for the lower stage. -/
def inclusion : lower A ⟶ absolute A where
  app T := by
    letI := T.base.toAlgebra
    letI := T.aug.toAlgebra
    letI := (T.aug.comp T.base).toAlgebra
    letI : IsScalarTower k T.P T.Q := IsScalarTower.of_algebraMap_eq
      (fun x => (T.base.commutes x).symm)
    letI : IsScalarTower T.P T.Q A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact ModuleCat.ofHom (fromBase k T.P T.Q A)
  naturality {T U} f := by
    letI := T.base.toAlgebra
    letI := U.base.toAlgebra
    letI := T.aug.toAlgebra
    letI := U.aug.toAlgebra
    letI := (T.aug.comp T.base).toAlgebra
    letI := (U.aug.comp U.base).toAlgebra
    letI : IsScalarTower k T.P T.Q := IsScalarTower.of_algebraMap_eq
      (fun x => (T.base.commutes x).symm)
    letI : IsScalarTower k U.P U.Q := IsScalarTower.of_algebraMap_eq
      (fun x => (U.base.commutes x).symm)
    letI : IsScalarTower T.P T.Q A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower U.P U.Q A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact congrArg ModuleCat.ofHom
      (fromBase_natural A f.left f.right (over_left f) f.over f.square).symm

/-- Second map of C.1 at each stage, killing the differentials of the lower algebra.
The square of a tower morphism gives compatibility when that algebra varies. -/
def projection : absolute A ⟶ relative A where
  app T := by
    letI := T.base.toAlgebra
    letI := T.aug.toAlgebra
    letI : IsScalarTower k T.P T.Q := IsScalarTower.of_algebraMap_eq
      (fun x => (T.base.commutes x).symm)
    exact ModuleCat.ofHom (toRelative k T.P T.Q A)
  naturality {T U} f := by
    letI := T.base.toAlgebra
    letI := U.base.toAlgebra
    letI := T.aug.toAlgebra
    letI := U.aug.toAlgebra
    letI : IsScalarTower k T.P T.Q := IsScalarTower.of_algebraMap_eq
      (fun x => (T.base.commutes x).symm)
    letI : IsScalarTower k U.P U.Q := IsScalarTower.of_algebraMap_eq
      (fun x => (U.base.commutes x).symm)
    exact congrArg ModuleCat.ofHom
      (toRelative_natural A f.left f.right f.over f.square).symm

end SHIGURE.Transitivity.Tower
