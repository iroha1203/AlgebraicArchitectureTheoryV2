import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalJointTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalBaseChange
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport

/-! # Generic composition of the original raw conditional transport factory

The original native comparison and fixed point are abstract here. The raw
primitive, original witness-fiber, and admissibility inputs generate the same
record comparison internally. Its three public laws are supplied directly to
the existing strict driver. No implementation of that driver is copied.
Actual polynomial R-algebra clients construct native and fixed internally and
partially apply this factory, retaining the original remaining input telescope.
-/

universe b hb c hc j hj
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Compose the checked original record factory and its exact readouts with
the checked two-stage strict driver, while every model family and raw input
remains a variable. The actual-mode caller supplies the internally generated
native comparison and its point before accepting any raw decorated data. -/
def rawOriginalConditionalStrictTransport
    {B : Type b} [Category.{hb} B]
    {FV FU : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
    (native : FamilyComparison FV FU)
    (side : EndpointChoice)
    (fixed : FamilyComparison (terminalGroupoidFamily (B := B))
      (modelComparisonFamily FV))
    (DV : ParameterData.{max c hc,hc,j,hj,b,hb} (changeFamily FV))
    (DU : ParameterData.{max c hc,hc,j,hj,b,hb} (changeFamily FU))
    (parameters : ∀ a, DV.decoration a ⟶
      ((comparisonOnChanges native).app a).op.toPseudoFunctor.comp (DU.decoration a))
    (witness : OriginalContextWitness (comparisonOnChanges native) DV DU parameters)
    (fiberNatural : OriginalContextFiberNatural
      (comparisonOnChanges native) DV DU parameters witness)
    (coherentV : ParameterCoherence DV) (coherentU : ParameterCoherence DU) :=
  fun unitFiber compositionFiber
    (extraV : ∀ a, Records (DV.decoration a) → Prop)
    (extraU : ∀ a, Records (DU.decoration a) → Prop)
    (keepV : ∀ {a a' : B} (f : a ⟶ a') x, extraV a x →
      extraV a' ((recordMap ((changeFamily FV).map f.toLoc).toFunctor
        (DV.decoration a) (DV.decoration a') (DV.map f)).obj x))
    (keepU : ∀ {a a' : B} (f : a ⟶ a') x, extraU a x →
      extraU a' ((recordMap ((changeFamily FU).map f.toLoc).toFunctor
        (DU.decoration a) (DU.decoration a') (DU.map f)).obj x))
    (keepContext : ∀ a x, extraV a x → extraU a
      ((recordMap ((comparisonOnChanges native).app a)
        (DV.decoration a) (DU.decoration a) (parameters a)).obj x)) =>
  originalConditionalStrictTransport (native := native)
    (DV := DV) (DU := DU) (parameters := parameters) (witness := @witness)
    (fiberNatural := @fiberNatural) (coherentV := coherentV) (coherentU := coherentU)
    (extraV := extraV) (extraU := extraU) (keepV := @keepV) (keepU := @keepU)
    (keepContext := keepContext) (K := originalAdmittedJointComparison
      (comparisonOnChanges native) DV DU parameters @witness @fiberNatural
      coherentV coherentU unitFiber @compositionFiber extraV extraU @keepV @keepU keepContext)
    (appLaw := fun a => originalAdmittedJointComparison_app
      (comparisonOnChanges native) DV DU parameters @witness @fiberNatural
      coherentV coherentU unitFiber @compositionFiber extraV extraU @keepV @keepU keepContext a)
    (gammaLaw := fun {_a _b} f x => heq_of_eq (originalAdmittedJointComparison_comparison
      (comparisonOnChanges native) DV DU parameters @witness @fiberNatural
      coherentV coherentU unitFiber @compositionFiber extraV extraU @keepV @keepU keepContext f x))
    (readoutLaw := fun a => originalAdmittedJointComparison_readout
      (comparisonOnChanges native) DV DU parameters @witness @fiberNatural
      coherentV coherentU unitFiber @compositionFiber extraV extraU @keepV @keepU keepContext a)
    (side := side) (fixed := fixed)

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport

/-! # Actual polynomial strict transport from the single original a_R

This part follows the accepted generic base-reindex and generic raw-input
strict factory in the same intended final module. No fixed family, generated
record comparison, readout law, unit/tower, or strict certificate is an input.
The remaining raw witness/admissibility/evaluation/selector telescope is that
of the original generic factory, specialized only once.
-/

universe u d hd
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open CategoryTheory AlgebraicGeometry SHIGURE.SemanticChanges
open SHIGURE.PolynomialRealizations

variable {K₀ : Type d} [Category.{hd} K₀]
  (D : SetTheory.ChosenInterpretations.{u} K₀)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  (R : Type u) [CommRing R]
  (a_R : ModelGroupoid
    ((totalCoefficientFamily (SheafContextFamilies.chosenCoefficientFamily D V)).obj
      ⟨Opposite.op (Spec (CommRingCat.of R))⟩))
  (side : EndpointChoice)

/-- The original single coefficient realization generates the fixed family
internally, and the original whole G3 comparison generates its R-algebra
restriction internally. The checked generic raw-input factory returns every
original remaining primitive/witness/evaluation argument and strict result. -/
def polynomialRAlgebraConditionalStrictTransport :=
  rawOriginalConditionalStrictTransport
    (FV := PolynomialCoefficientPoints.algebraFamily D V R)
    (FU := PolynomialCoefficientPoints.algebraFamily D U R)
    (polynomialAlgebraContextComparison D inside R) side
    (PolynomialCoefficientPoints.fixedPoint D V R a_R)

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport

namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section ActualPolynomialWholeChanges

open SHIGURE.PolynomialRealizations SheafContextFamilies

variable {K₀ : Type d} [Category.{hd} K₀]
  (D : SetTheory.ChosenInterpretations.{u} K₀)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {U V : D.ClosedContextFamily}

/-- The same constructed G3 comparison acts on every original whole change
and all its invertible comparisons, with its existing full unit/tower. -/
def polynomialWholeChanges (inside : U ≤ V) :
    FamilyComparison (changeFamily (totalCoefficientFamily (chosenCoefficientFamily D V)))
      (changeFamily (totalCoefficientFamily (chosenCoefficientFamily D U))) :=
  comparisonOnChanges (polynomialContextJointComparison D inside)

/-- Every nerve level uses the existing weak-family construction on the same
independent actual polynomial modes; its units/towers are those original ones. -/
def polynomialWholeNerveFamily (C : D.ClosedContextFamily) (n : ℕ) :=
  changeNerveFamily (totalCoefficientFamily (chosenCoefficientFamily D C)) n

/-- The original whole context functor acts on all original chains and their
whole comparisons by the existing composable-arrow/core functor. -/
def polynomialContextNerve (inside : U ≤ V) (X : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (n : ℕ) :
    ChangeNerveGroupoid ((totalCoefficientFamily (chosenCoefficientFamily D V)).obj ⟨X⟩) n ⥤
      ChangeNerveGroupoid ((totalCoefficientFamily (chosenCoefficientFamily D U)).obj ⟨X⟩) n :=
  changeNerveMap ((polynomialContextJointComparison D inside).app X) n

/-- The same original coefficient/context cell transports the entire chain,
including all comparison inverses, on every nerve level. -/
def polynomialContextNerveInterchange (inside : U ≤ V)
    {X Y : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : X ⟶ Y) (n : ℕ) :
    polynomialContextNerve D inside X n ⋙
        changeNerveMap (totalCoefficientMap (chosenCoefficientFamily D U) f) n ≅
      changeNerveMap (totalCoefficientMap (chosenCoefficientFamily D V) f) n ⋙
        polynomialContextNerve D inside Y n :=
  (changeNerveMapComp ((polynomialContextJointComparison D inside).app X)
    (totalCoefficientMap (chosenCoefficientFamily D U) f) n).symm ≪≫
      changeNerveMapIso ((polynomialContextJointComparison D inside).naturality f).symm n ≪≫
        changeNerveMapComp (totalCoefficientMap (chosenCoefficientFamily D V) f)
          ((polynomialContextJointComparison D inside).app Y) n

/-- Every original long edge is mapped by that same whole context functor. -/
theorem polynomialContextNerve_edge (inside : U ≤ V) (X : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
    {n : ℕ} (chain : ChangeNerveGroupoid
      ((totalCoefficientFamily (chosenCoefficientFamily D V)).obj ⟨X⟩) n)
    (a b : Fin (n+1)) (order : a ≤ b) :
    changeNerveEdge ((polynomialContextNerve D inside X n).obj chain) a b order =
      ((polynomialContextJointComparison D inside).app X).map
        (changeNerveEdge chain a b order) :=
  changeNerveMap_edge ((polynomialContextJointComparison D inside).app X) chain a b order

/-- All original simplex maps, hence faces and degeneracies, commute with
the same context action before specializing any chain or conditional solution. -/
theorem polynomialContextNerve_simplex (inside : U ≤ V) (X : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    polynomialContextNerve D inside X n.len ⋙
        changeNerveSimplexMap ((totalCoefficientFamily (chosenCoefficientFamily D U)).obj ⟨X⟩) θ =
      changeNerveSimplexMap ((totalCoefficientFamily (chosenCoefficientFamily D V)).obj ⟨X⟩) θ ⋙
        polynomialContextNerve D inside X m.len :=
  changeNerveMap_simplex ((polynomialContextJointComparison D inside).app X) θ

end ActualPolynomialWholeChanges

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport

namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory SHIGURE.SemanticChanges

variable {K₀ : Type d} [Category.{hd} K₀]
  (D : SetTheory.ChosenInterpretations.{u} K₀)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  (R : Type u) [CommRing R]

/-- The R-algebra endpoint uses the same original whole context functor at
its actual affine test. This identifies all changes and every nerve level. -/
theorem polynomialAlgebraContextComparison_app (S : CommAlgCat.{u} R) :
    (polynomialAlgebraContextComparison D inside R).app S =
      (polynomialContextJointComparison D inside).app
        ((PolynomialCoefficientPoints.algebraSpecTests R).obj S) := rfl

/-- Every algebra arrow retains the same original coefficient/context cell.
In particular the nerve interchange specializes on this exact Spec arrow. -/
theorem polynomialAlgebraContextComparison_naturality
    {S T : CommAlgCat.{u} R} (f : S ⟶ T) :
    (polynomialAlgebraContextComparison D inside R).naturality f =
      (polynomialContextJointComparison D inside).naturality
        ((PolynomialCoefficientPoints.algebraSpecTests R).map f) := rfl

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
