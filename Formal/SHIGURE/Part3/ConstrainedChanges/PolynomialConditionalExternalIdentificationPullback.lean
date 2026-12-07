import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalExternalIdentificationFixedRebase
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialExternalIdentificationEndpointPullback

/-! # The actual conditional record endpoints over a coefficient/context edge -/

universe u d hd c hc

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
local notation "fixedV" => PolynomialCoefficientPoints.fixedPoint D V R a_R
local notation "fixedU" => PolynomialCoefficientPoints.fixedPoint D U R
  (restrictedFixedBaseMode D inside R a_R)

section
variable {S T : CommAlgCat.{u} R} (f : S ⟶ T)

/-- The actual second mode transport restricts the context at S and
then applies the original coefficient functor. -/
abbrev polynomialAlgebraContextSecondModeTransport :=
  (transport).app S ⋙ ((FU).map f.toLoc).toFunctor

local notation "rightMode" => polynomialAlgebraContextSecondModeTransport D inside R f
local notation "aS" => Functor.obj (FamilyComparison.app fixedV S) (Discrete.mk PUnit.unit)
local notation "aT" => Functor.obj (FamilyComparison.app fixedU T) (Discrete.mk PUnit.unit)

/-- The common fixed target for the two orders is the original restricted
base model extended to T. The original context fixed comparison over S
and the original coefficient compositor give its identification. -/
def polynomialAlgebraContextFixedTargetIso :
    (rightMode).core.obj aS ≅ aT :=
  ((FU).map f.toLoc).toFunctor.core.mapIso
    (Core.isoMk (polynomialAlgebraContextFixedRealizationIso D inside R a_R S)) ≪≫
      (((fixedU).naturality f).app ⟨PUnit.unit⟩).symm

variable {C : Type c} [Groupoid.{hc} C]

/-- Select the actual endpoint of the original record change. -/
private abbrev originalRecordEndpoint
    (record : C ⥤ ChangeGroupoid ((FV).obj ⟨S⟩)) (choice : EndpointChoice) :
    C ⥤ ModelGroupoid ((FV).obj ⟨S⟩) :=
  record ⋙ choice.functor ((FV).obj ⟨S⟩)

/-- Both actual transports of the whole record and its fixed
identification retain the same original record and agree at the scalar
image of the original restricted realization. -/
abbrev polynomialAlgebraContextFixedEndpointOrderComparison
    (record : C ⥤ ChangeGroupoid ((FV).obj ⟨S⟩)) (choice : EndpointChoice) :
    let endpoint := originalRecordEndpoint D (V := V) R (S := S) record choice
    modelFixedEndpointOrderLeft endpoint
      ((transport).naturality f) aS aT
      (polynomialAlgebraContextFixedTargetIso D inside R a_R f) ≅
    modelFixedEndpointOrderRight (R := rightMode) endpoint
      aS aT (polynomialAlgebraContextFixedTargetIso D inside R a_R f) :=
  let endpoint := originalRecordEndpoint D (V := V) R (S := S) record choice
  modelFixedEndpointOrderComparison
    (R := rightMode) endpoint ((transport).naturality f) aS aT
    (polynomialAlgebraContextFixedTargetIso D inside R a_R f)
    (fun (x : EndpointFiber endpoint aS) =>
      polynomialAlgebraContextFixedIdentification_square D inside R a_R f x.iso.hom.iso)

end

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
