import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalBaseChange

/-! # The coefficient/context square of an actual external identification

The endpoint of the identification is the scalar image of the single
original realization. The other endpoint and the full identification are
arbitrary actual polynomial modes and arrows in the given supported context.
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

/-- The original coefficient action gives the actual fixed mode on each
test algebra, retaining its original theory and model. -/
private abbrev fixedModeAt (S : CommAlgCat.{u} R) : (PolynomialCoefficientPoints.algebraFamily D V R).obj ⟨S⟩ :=
  (((PolynomialCoefficientPoints.fixedPoint D V R a_R).app S).obj ⟨PUnit.unit⟩).of

/-- The two original transports of an arbitrary actual identification of
an endpoint with the fixed realization commute through the owning
coefficient/context comparison at that endpoint and that fixed realization. -/
theorem polynomialAlgebraContextFixedIdentification_square
    {S T : CommAlgCat.{u} R} (f : S ⟶ T) {X : (PolynomialCoefficientPoints.algebraFamily D V R).obj ⟨S⟩}
    (α : X ≅ fixedModeAt D (V := V) R a_R S) :
    ((((FV).map f.toLoc).toFunctor ⋙ (transport).app T).mapIso α) ≪≫
        ((transport).naturality f).app (fixedModeAt D (V := V) R a_R S) =
      ((transport).naturality f).app X ≪≫
        (((transport).app S ⋙ ((FU).map f.toLoc).toFunctor).mapIso α) := by
  apply Iso.ext
  exact ((transport).naturality f).hom.naturality α.hom

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
