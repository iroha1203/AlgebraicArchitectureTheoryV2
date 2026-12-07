import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedPullbackTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalExternalIdentificationPullback
import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily

/-! # Evaluated and strict transports of an arbitrary external identification

Display the transported change with the original record, and evaluate both
orders against the same target evaluation and subset. The actual native
comparison supplies the equality of values, including when evaluation
depends on the whole external identification.
-/

universe u d hd c hc w

noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open CategoryTheory AlgebraicGeometry SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor
open SHIGURE.PolynomialRealizations

/-- Display the transported change at its literal selected endpoint. This
moves only the endpoint readout and retains the original record. -/
private def displayTransportedRecordEndpoint {C M N : Type*} [Groupoid C] [Category M] [Category N]
    (Φ : C ⥤ ChangeGroupoid M) (G : M ⥤ N) (p : EndpointChoice) (a : ModelGroupoid N) :
    EndpointFiber ((Φ ⋙ p.functor M) ⋙ G.core) a ⥤
      EndpointFiber ((Φ ⋙ mapChanges G) ⋙ p.functor N) a :=
  endpointFiberMap (𝟭 C) (𝟭 (ModelGroupoid N))
    (eqToIso (by cases p <;> rfl)) a a (Iso.refl _)

/-- Read both orders against the same target evaluation. The comparison
arrow supplies the required equality for the first order on each record. -/
private def evaluateComparedOrders {C D W : Type*} [Groupoid C] [Groupoid D]
    {L R : C ⥤ D} (κ : L ≅ R) (evaluation : D ⥤ Discrete W) (V : Set W) :=
  evaluatedPullbackTransportComparison (R ⋙ evaluation) evaluation V L R κ
    (fun x => Discrete.eq_of_hom (evaluation.map (κ.hom.app x))) (fun _ => rfl)

variable {J : Type d} [Category.{hd} J]
  (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : Type u) [CommRing R]
  (a_R : ModelGroupoid
    ((totalCoefficientFamily (SheafContextFamilies.chosenCoefficientFamily D V)).obj
      ⟨Opposite.op (Spec (CommRingCat.of R))⟩))
  {S T : CommAlgCat.{u} R} (f : S ⟶ T)
  {C : Type c} [Groupoid.{hc} C]
  (Φ : C ⥤ ChangeGroupoid ((PolynomialCoefficientPoints.algebraFamily D V R).obj ⟨S⟩))
  (side : EndpointChoice)

local notation "rightMode" => polynomialAlgebraContextSecondModeTransport D inside R f
local notation "targetFixed" => Functor.obj
  (FamilyComparison.app (PolynomialCoefficientPoints.fixedPoint D U R
    (restrictedFixedBaseMode D inside R a_R)) T) (Discrete.mk PUnit.unit)
local notation "targetRecords" => Functor.comp Φ (mapChanges rightMode)

/-- The original record supplies the displayed actual transported change;
read its selected endpoint in the target context. -/
private abbrev displayedTargetEndpoint :=
  targetRecords ⋙ side.functor ((PolynomialCoefficientPoints.algebraFamily D U R).obj ⟨T⟩)

/-- Compare both native orders on the literal endpoint of the displayed
transported record. This uses the actual coefficient/context κ. -/
def polynomialAlgebraContextDisplayedEndpointOrderComparison :=
  Functor.isoWhiskerRight
    (polynomialAlgebraContextFixedEndpointOrderComparison D inside R a_R f Φ side)
    (displayTransportedRecordEndpoint Φ rightMode side targetFixed)

variable {W : Type w}

/-- Impose the target subset on either transported record. The source
evaluation is the pullback of the declared target evaluation along the
second order. Comparison invariance proves the first order has the same
value on the same record and external identification. -/
def polynomialAlgebraContextEvaluatedOrderComparison
    (evaluation : EndpointFiber (displayedTargetEndpoint D inside R f Φ side) targetFixed ⥤ Discrete W)
    (V₀ : Set W) :=
  evaluateComparedOrders
    (polynomialAlgebraContextDisplayedEndpointOrderComparison D inside R a_R f Φ side)
    evaluation V₀

/-- Restore the strict displayed representation by the existing two-step
equivalence. The evaluation and permitted subset are the original target data. -/
def polynomialAlgebraContextStrictOrderComparison
    (evaluation : EndpointFiber (displayedTargetEndpoint D inside R f Φ side) targetFixed ⥤ Discrete W)
    (V₀ : Set W) :=
  Functor.isoWhiskerRight
    (polynomialAlgebraContextEvaluatedOrderComparison D inside R a_R f Φ side evaluation V₀)
    (evaluatedPresentation (strictEndpointPresentation targetRecords side targetFixed)
      evaluation V₀).inverse

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
