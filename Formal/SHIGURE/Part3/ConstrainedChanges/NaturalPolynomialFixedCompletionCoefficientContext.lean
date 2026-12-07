import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionFixedCoefficientContext
import Formal.SHIGURE.Part3.ConstrainedChanges.NaturalPolynomialFixedCompletionSupportedContext

/-! # Coefficients and supported contexts of the same original natural polynomial records -/

universe u d hd x j hj k hk c hc ev hev w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges DeclarationContext PolynomialRealizations

variable {I : Type d} [Category.{hd} I]
  (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  (i : I) {U V : D.ClosedContextFamily} (inside : U ≤ V)
  {R S : CommRingCat.{u}} (f : R ⟶ S)
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ NaturalModels R (Selected.theory (V.val i)))
  {C : Type c} [Groupoid.{hc} C]
  (records : C ⥤ NaturalPolynomialFixedCompletion R ((ContextFamilies.chosenTheory D V).obj i) ι fixed)

local notation "restrictR" => (ContextFamilies.contextRestrictionFunctor (R := R) (inside i))
local notation "restrictS" => (ContextFamilies.contextRestrictionFunctor (R := S) (inside i))
local notation "coefficientU" =>
  (CoefficientTheoryFamily.coefficientChange polynomialCoefficientFamily f (Functor.obj (ContextFamilies.chosenTheory D U) i))
local notation "coefficientV" =>
  (CoefficientTheoryFamily.coefficientChange polynomialCoefficientFamily f (Functor.obj (ContextFamilies.chosenTheory D V) i))
local notation "originalReadout" =>
  Equivalence.functor (naturalPolynomialFixedCompletionEquivalence R (Functor.obj (ContextFamilies.chosenTheory D V) i) ι fixed)

/-- The context-order row supplies Setting 7.1's actual cell on the same original natural models. -/
def naturalPolynomialFixedCoefficientContextChi :
    restrictR ⋙ coefficientU ≅ coefficientV ⋙ restrictS :=
  (ContextFamilies.contextCoefficientFamily (D.presentation i)).interchange f
    (homOfLE (inside i))

/-- The natural polynomial χ compares the two restorations of the same primitive records and witnesses. -/
def naturalPolynomialFixedGivenCoefficientContextSelectorRestoration
    (hinj : Function.Injective ι.obj)
    {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
    (evaluation : C ⥤ E) (selector : W ⥤ E) :=
  givenCompletionFixedCoefficientContextRestoration ι fixed (records ⋙ originalReadout)
    restrictR coefficientU coefficientV restrictS
    (naturalPolynomialFixedCoefficientContextChi D i inside f) hinj evaluation selector

end SHIGURE.ConstrainedChanges
end
