import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientTransport

/-! # Unit and composition squares for projective quotient tables

## Implementation notes

The local changes restrict the tests, while the presentation changes use
the tensor product on coordinate algebras. We identify both unit diagrams
and both pasted composition diagrams for exactly these changes, retaining
the endpoint transports of the original functor equalities.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open CategoryTheory CategoryTheory.Functor

noncomputable section

variable {R : Type u} [CommRing R]

/-- Reading commutes with the unit comparison on the actual tensor extensions. -/
theorem reading_unit (R : Type u) [CommRing R] :
    isoWhiskerLeft (reading R) (Domain.unitIso R) ≪≫ (reading R).rightUnitor =
      eqToIso (reading_coefficients R) ≪≫ isoWhiskerRight (Presentation.unitIso R) (reading R) ≪≫
        (reading R).leftUnitor :=
  reading_unit_transport (reading R) (assembly R) (reading_assembly R) (assembly_reading R)
    (Domain.coefficients_eq (R := R) R) (Presentation.unitIso R) (Domain.unitIso R)
    rfl (reading_coefficients R)

/-- The assembled unit equals the given comparison of quotient sheaves. -/
theorem assembly_unit (R : Type u) [CommRing R] :
    isoWhiskerRight (Domain.unitIso R) (assembly R) ≪≫ (assembly R).leftUnitor =
      eqToIso (coefficients_assembly R) ≪≫ isoWhiskerLeft (assembly R) (Presentation.unitIso R) ≪≫
        (assembly R).rightUnitor :=
  assembly_unit_transport (reading R) (assembly R) (reading_assembly R) (assembly_reading R)
    (Domain.coefficients_eq (R := R) R) (Presentation.unitIso R) (Domain.unitIso R)
    rfl (coefficients_assembly R)

variable (S T : Type u) [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- The comparison for a pair of scalar extensions commutes with the
pasted reading square on the entire category of presentations. -/
theorem reading_tower :
    isoWhiskerLeft (reading R) (Domain.towerIso S T) ≪≫
        eqToIso (reading_coefficients (R := R) T) =
      (Functor.associator (reading R) (Domain.coefficients S) (Domain.coefficients T)).symm ≪≫
        isoWhiskerRight (eqToIso (reading_coefficients (R := R) S)) (Domain.coefficients T) ≪≫
        Functor.associator (Presentation.coefficients S) (reading S) (Domain.coefficients T) ≪≫
        isoWhiskerLeft (Presentation.coefficients S)
          (eqToIso (reading_coefficients (R := S) T)) ≪≫
        (Functor.associator (Presentation.coefficients S) (Presentation.coefficients T)
          (reading T)).symm ≪≫
        isoWhiskerRight (Presentation.towerIso S T) (reading T) :=
  reading_composite_transport (reading R) (assembly R) (reading S) (reading T)
    (Domain.two_restrictions (R := R) S T) (Domain.coefficients_eq (R := R) T)
    (Presentation.towerIso S T) (Domain.towerIso S T) rfl (reading_assembly R)
    (reading_coefficients S) (reading_coefficients T) (reading_coefficients T)

/-- Assembly intertwines the local tower comparison and the canonical
one on the quotient algebra sheaves, with the prescribed endpoint maps. -/
theorem assembly_tower :
    isoWhiskerRight (Domain.towerIso S T) (assembly T) ≪≫
        eqToIso (coefficients_assembly (R := R) T) =
      Functor.associator (Domain.coefficients S) (Domain.coefficients T) (assembly T) ≪≫
        isoWhiskerLeft (Domain.coefficients S) (eqToIso (coefficients_assembly (R := S) T)) ≪≫
        (Functor.associator (Domain.coefficients S) (assembly S)
          (Presentation.coefficients T)).symm ≪≫
        isoWhiskerRight (eqToIso (coefficients_assembly (R := R) S))
          (Presentation.coefficients T) ≪≫
        Functor.associator (assembly R) (Presentation.coefficients S)
          (Presentation.coefficients T) ≪≫
        isoWhiskerLeft (assembly R) (Presentation.towerIso S T) :=
  assembly_composite_transport (assembly R) (assembly S) (reading T) (assembly T)
    (Domain.two_restrictions (R := R) S T) (Domain.coefficients_eq (R := R) T)
    (Presentation.towerIso S T) (Domain.towerIso S T) rfl (reading_assembly T)
    (coefficients_assembly S) (coefficients_assembly T) (coefficients_assembly T)

end

end SHIGURE.Reconstruction.ProjectiveEquation
