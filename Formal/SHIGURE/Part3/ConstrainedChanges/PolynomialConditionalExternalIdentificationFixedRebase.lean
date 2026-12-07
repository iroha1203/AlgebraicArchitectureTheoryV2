import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalExternalIdentificationTransport

/-! # The actual fixed target after supported polynomial context restriction

The fixed realization is restricted at the original ring. The owning
coefficient/context cell identifies its scalar image with the restriction
of the original scalar image at each test algebra.
-/

universe u d hd

noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open CategoryTheory AlgebraicGeometry SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor
open SHIGURE.PolynomialRealizations

variable {J : Type d} [Category.{hd} J]
  (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  (R : Type u) [CommRing R]
  (a_R : ModelGroupoid
    ((totalCoefficientFamily (SheafContextFamilies.chosenCoefficientFamily D V)).obj
      ⟨Opposite.op (Spec (CommRingCat.of R))⟩))

local notation "FV" => PolynomialCoefficientPoints.algebraFamily D V R
local notation "FU" => PolynomialCoefficientPoints.algebraFamily D U R
local notation "transport" => polynomialAlgebraContextComparison D inside R

/-- The restricted fixed model over R is obtained from the single original
fixed model by the actual supported context functor. -/
def restrictedFixedBaseMode :
    ModelGroupoid
      ((totalCoefficientFamily (SheafContextFamilies.chosenCoefficientFamily D U)).obj
        ⟨Opposite.op (Spec (CommRingCat.of R))⟩) :=
  ⟨((transport).app (CommAlgCat.of R R)).obj a_R.of⟩

/-- The unrestricted native fixed mode is the scalar image of the given
original fixed realization. -/
private abbrev fixedModeBeforeContext (S : CommAlgCat.{u} R) : (PolynomialCoefficientPoints.algebraFamily D V R).obj ⟨S⟩ :=
  (((PolynomialCoefficientPoints.fixedPoint D V R a_R).app S).obj ⟨PUnit.unit⟩).of

/-- The restricted native fixed mode is the scalar image of the same
realization after supported restriction at R. -/
private abbrev fixedModeAfterContext (S : CommAlgCat.{u} R) : (PolynomialCoefficientPoints.algebraFamily D U R).obj ⟨S⟩ :=
  (((PolynomialCoefficientPoints.fixedPoint D U R (restrictedFixedBaseMode D inside R a_R)).app S).obj
    ⟨PUnit.unit⟩).of

/-- The original coefficient/context cell supplies the comparison with the
fixed target chosen over R. No independent family of fixed models is used. -/
def polynomialAlgebraContextFixedRealizationIso (S : CommAlgCat.{u} R) :
    ((transport).app S).obj (fixedModeBeforeContext D (V := V) R a_R S) ≅
      fixedModeAfterContext D inside R a_R S :=
  ((transport).naturality (coefficientStructureMap S)).app a_R.of

/-- Restrict an arbitrary actual external identification and use the
owning comparison to land at the scalar image of the restricted fixed target. -/
def polynomialAlgebraContextFixedIdentification
    (S : CommAlgCat.{u} R) {X : (PolynomialCoefficientPoints.algebraFamily D V R).obj ⟨S⟩}
    (α : X ≅ fixedModeBeforeContext D (V := V) R a_R S) :
    ((transport).app S).obj X ≅ fixedModeAfterContext D inside R a_R S :=
  ((transport).app S).mapIso α ≪≫ polynomialAlgebraContextFixedRealizationIso D inside R a_R S

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
