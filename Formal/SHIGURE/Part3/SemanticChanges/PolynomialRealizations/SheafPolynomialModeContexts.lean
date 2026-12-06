import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialContextFamily
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonArrowIsomorphisms

/-! # Original total-mode declaration restriction

The existing chosen context family acts on every whole polynomial model,
all original sheaf maps and their full comparisons. Its original supported
representatives, required Laws and scheme unit/tower cells are retained.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section GeneralFamilyState

universe cb tj tjh ch co
open SHIGURE.SemanticChanges

/-- The exact whole native state Eq, shared before specializing a coefficient family:
`((CoGrothendieck.map (F.map b.toLoc)).map H).fiber =
  (F.coefficientChange b M.base).map H.fiber ≫ (F.interchange b H.base).hom.app N.fiber`.
This transparent formula retains the original entire Hom and the same constructed χ.

## Implementation notes

Sharing the exact Eq as a named result prevents repeated elaboration and kernel
comparison of the concrete family endpoints. It introduces no new hypothesis or
admissibility condition: the owning map-fiber theorem proves it for every family
and every Hom. Consequently a negative instance of this constructor readout does
not exist; positive and negative semantic state-square examples are provided by
`FramedModeOriginalExamples` for the original models and maps. -/
def polynomialModeContextStateFormula
    {B : Type cb} {J : Type tj} [SmallCategory B] [Category.{tjh} J]
    (F : CoefficientTheoryFamily.{cb,tj,cb,tjh,ch,co} Bᵒᵖ J)
    {R S : Bᵒᵖ} (b : R ⟶ S) {M N : TotalCategory (F.obj ⟨R⟩)} (H : M ⟶ N) : Prop :=
    ((Pseudofunctor.CoGrothendieck.map (F.map b.toLoc)).map H).fiber =
      (F.coefficientChange b M.base).map H.fiber ≫
        (F.interchange b H.base).hom.app N.fiber

/-- The original owning map-fiber theorem proves the complete shared Eq for every family and Hom. -/
private theorem coefficientFamily_totalMap_state
    {B : Type cb} {J : Type tj} [SmallCategory B] [Category.{tjh} J]
    (F : CoefficientTheoryFamily.{cb,tj,cb,tjh,ch,co} Bᵒᵖ J)
    {R S : Bᵒᵖ} (b : R ⟶ S) {M N : TotalCategory (F.obj ⟨R⟩)} (H : M ⟶ N) :
    polynomialModeContextStateFormula F b H := by
  exact Pseudofunctor.CoGrothendieck.map_map_fiber (F.map b.toLoc) H

end GeneralFamilyState

section ChosenModeContexts

universe j h
open DeclarationContext
open SHIGURE.SemanticChanges
open SheafContextFamilies

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {C E : D.ClosedContextFamily} (inside : C ≤ E) (X : Scheme.{u})

/-- Actual declaration restriction acts on the whole chosen total mode,
using its existing strong transformation and the original representative supports. -/
def polynomialChosenModeContextChange :
    TotalCategory ((chosenContextFamily D X).obj (.mk (op E))) ⥤
      TotalCategory ((chosenContextFamily D X).obj (.mk (op C))) :=
  Pseudofunctor.CoGrothendieck.map
    ((chosenContextFamily D X).map (homOfLE inside).op.toLoc)

/-- The total action keeps the original theory index, including all chosen arrows. -/
theorem polynomialChosenModeContextChange_base
    (M : TotalCategory ((chosenContextFamily D X).obj (.mk (op E)))) :
    ((polynomialChosenModeContextChange D inside X).obj M).base = M.base := rfl

/-- Every original required Law is retained as the complete original native
name reduct on all test schemes, rather than as a fresh preservation premise. -/
theorem polynomialChosenModeContextChange_native
    (M : TotalCategory ((chosenContextFamily D X).obj (.mk (op E))))
    (W : Scheme.{u}) (g : W ⟶ X) :
    (((polynomialChosenModeContextChange D inside X).obj M).fiber).toModel W g =
      (Selected.modelRestriction (inside M.base)).obj (M.fiber.toModel W g) := by
  change ((contextRestrictionFunctor (inside M.base)).obj M.fiber).toModel W g = _
  exact contextRestriction_native (inside M.base) M.fiber W g

/-- Every original total arrow keeps the original context restriction of its
whole state followed by the same family interchange cell χ. -/
theorem polynomialChosenModeContextChange_state
    {M N : TotalCategory ((chosenContextFamily D X).obj (.mk (op E)))} (H : M ⟶ N) :
    @polynomialModeContextStateFormula.{max j u, j, h, u, u+1}
    D.ClosedContextFamily J
    (@Preorder.smallCategory D.ClosedContextFamily (inferInstance : Preorder D.ClosedContextFamily))
    ‹Category.{h} J› (chosenContextFamily D X) (op E) (op C) (homOfLE inside).op M N H := by
  exact @coefficientFamily_totalMap_state.{max j u, j, h, u, u+1}
    D.ClosedContextFamily J
    (@Preorder.smallCategory D.ClosedContextFamily (inferInstance : Preorder D.ClosedContextFamily))
    ‹Category.{h} J› (chosenContextFamily D X) (op E) (op C) (homOfLE inside).op M N H

/-- This χ is exactly the equality-induced cell of the original supported
representative square, with both source and target context inclusions. -/
theorem polynomialChosenModeContextChange_interchange {i t : J} (f : i ⟶ t) :
    (chosenContextFamily D X).interchange (homOfLE inside).op f =
      eqToIso (congrArg Cat.Hom.toFunctor
        ((chosenContextRows D X).square (homOfLE inside).op f.op)) :=
  (chosenContextRows D X).readInterchange
    (chosen_context_unit_natural D X) (chosen_context_comp_natural D X)
    (homOfLE inside).op f

/-- Arbitrary scheme change commutes on the whole original fixed-context
fiber, covering all independent objects and every noninvertible sheaf arrow. -/
theorem polynomialChosenModeContextChange_scheme_square {Y : Scheme.{u}}
    (f : Y ⟶ X) (i : J) :
    contextRestrictionFunctor (X := X) (inside i) ⋙
        LocallyFreePolynomialModels.pullbackFunctor f =
      LocallyFreePolynomialModels.pullbackFunctor f ⋙
        contextRestrictionFunctor (inside i) :=
  contextRestriction_scheme_square (inside i) f

/-- The existing native scheme unit supplies the actual context-name
modification, before evaluation on any original model or state arrow. -/
theorem polynomialChosenModeContextChange_scheme_unit (i : J) :
    LocallyFreePolynomialModels.schemeRows.UnitAt (op X)
      ((ContextFamilies.contextTheory (D.presentation i)).map (homOfLE (inside i))).op :=
  context_coefficientUnit (inside i) (op X)

/-- The same actual context-name arrow retains the native module pullback
tower for arbitrary, possibly nonflat, successive coefficient maps. -/
theorem polynomialChosenModeContextChange_scheme_tower {Y Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (i : J) :
    LocallyFreePolynomialModels.schemeRows.CompAt f.op g.op
      ((ContextFamilies.contextTheory (D.presentation i)).map (homOfLE (inside i))).op :=
  context_coefficientComposition (inside i) f.op g.op

/-- The actual whole context functor carries all original comparisons,
including both inverse endpoints, by the existing arrow-category functor. -/
def polynomialChosenModeContextChange_comparison
    {M N M' N' : TotalCategory ((chosenContextFamily D X).obj (.mk (op E)))}
    {H : M ⟶ N} {K : M' ⟶ N'}
    (c : TotalComparison ((chosenContextFamily D X).obj (.mk (op E))) H K) :=
  (polynomialChosenModeContextChange D inside X).mapArrow.mapIso c.toArrowIso

end ChosenModeContexts

end SHIGURE.PolynomialRealizations
