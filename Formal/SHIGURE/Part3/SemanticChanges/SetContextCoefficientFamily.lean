import Formal.SHIGURE.Part3.SemanticChanges.OrderedSetContextModels
import Formal.SHIGURE.Part3.SemanticChanges.TheoryRowsReindex

/-! # Coherent context transport on actual set-model total categories

The coefficient index here is the ordered context family itself. Existing
row assembly supplies all unit/composition modifications and their interchange.
Its strong transformations act on the existing total category, including every
noninvertible state map.
-/

open CategoryTheory Opposite
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u j h b bh

noncomputable section

namespace SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations

open DeclarationContext

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- Native set models with contexts as coefficient indices and the original theory-arrow index. -/
def contextRows : TheoryRows D.ClosedContextFamilyᵒᵖ Jᵒᵖ where
  coeff i := (D.contextModelsAt i.unop).toPseudoFunctor'
  pull U f := (D.models U.unop).map f
  pull_id U i := (D.models U.unop).map_id i
  pull_comp U f g := (D.models U.unop).map_comp f g
  square h f := (D.contextRestriction (leOfHom h.unop)).naturality f

/-- Coefficient units are equality transports of the existing context model functors. -/
theorem contextRows_unitNatural (U : D.ClosedContextFamilyᵒᵖ) :
    D.contextRows.UnitNatural U := by
  intro X Y f
  unfold TheoryRows.UnitAt
  simp only [contextRows, Functor.toPseudoFunctor'_mapId, eqToIso.hom,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- Coefficient composition is equality transport of native successive context reducts. -/
theorem contextRows_compNatural {U V W : D.ClosedContextFamilyᵒᵖ}
    (f : U ⟶ V) (g : V ⟶ W) : D.contextRows.CompNatural f g := by
  intro X Y i
  unfold TheoryRows.CompAt
  simp only [contextRows, Functor.toPseudoFunctor'_mapComp, eqToIso.hom,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- All context/theory units, composites and interchanges come from the existing row assembler. -/
def contextCoefficientFamily : CoefficientTheoryFamily D.ClosedContextFamilyᵒᵖ J :=
  D.contextRows.assemble D.contextRows_unitNatural D.contextRows_compNatural

/-- The coherent family's fiber is the actual native selected-model category. -/
theorem contextCoefficientFamily_fiber (U : D.ClosedContextFamily) (i : J) :
    D.contextCoefficientFamily.fiber (op U) i =
      Cat.of (Model (Selected.theory (U.val i))) := rfl

/-- Theory transport remains the actual supported representative's pullback. -/
theorem contextCoefficientFamily_theoryPullback (U : D.ClosedContextFamily)
    {i m : J} (f : i ⟶ m) :
    D.contextCoefficientFamily.theoryPullback (op U) f =
      (U.property.representative f).restrictedInterpretation.pullback := rfl

/-- Context transport remains the existing Part I declaration-restriction functor. -/
theorem contextCoefficientFamily_change {U V : D.ClosedContextFamily}
    (inside : U ≤ V) (i : J) :
    D.contextCoefficientFamily.coefficientChange (homOfLE inside).op i =
      Selected.modelRestriction (inside i) := rfl

/-- The context/theory interchange is the actual native model square, as an isomorphism. -/
theorem contextCoefficientFamily_interchange {U V : D.ClosedContextFamily}
    (inside : U ≤ V) {i m : J} (f : i ⟶ m) :
    D.contextCoefficientFamily.interchange (homOfLE inside).op f =
      eqToIso (D.model_restriction_square inside f) :=
  D.contextRows.readInterchange D.contextRows_unitNatural D.contextRows_compNatural
    (homOfLE inside).op f

/-- Restrict actual total objects and all theory-changing state maps along a closed context inclusion. -/
def contextModelRestriction {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    TotalCategory (D.models V).toPseudoFunctor' ⥤
      TotalCategory (D.models U).toPseudoFunctor' :=
  Pseudofunctor.CoGrothendieck.map (D.contextRows.change (homOfLE inside).op)

/-- Total context restriction keeps the same original theory index. -/
@[simp] theorem contextModelRestriction_base {U V : D.ClosedContextFamily}
    (inside : U ≤ V) (A : TotalCategory (D.models V).toPseudoFunctor') :
    ((D.contextModelRestriction inside).obj A).base = A.base := rfl

/-- Its state object is the actual native declaration reduct of the original model. -/
theorem contextModelRestriction_fiber {U V : D.ClosedContextFamily}
    (inside : U ≤ V) (A : TotalCategory (D.models V).toPseudoFunctor') :
    ((D.contextModelRestriction inside).obj A).fiber =
      (Selected.modelRestriction (inside A.base)).obj A.fiber := rfl

/-- The total state arrow is the native reduct followed by the constructed context/theory interchange. -/
theorem contextModelRestriction_state {U V : D.ClosedContextFamily}
    (inside : U ≤ V) {A E : TotalCategory (D.models V).toPseudoFunctor'} (f : A ⟶ E) :
    ((D.contextModelRestriction inside).map f).fiber =
      (Selected.modelRestriction (inside A.base)).map f.fiber ≫
        (D.contextCoefficientFamily.interchange (homOfLE inside).op f.base).hom.app E.fiber := rfl

/-- Independent ring coefficients retain the native set model row and identity coefficient action. -/
def setContextCoefficientFamily (B : Type b) [Category.{bh} B] (U : D.ClosedContextFamily) :
    CoefficientTheoryFamily B J := constantCoefficientFamily B (D.models U).toPseudoFunctor'

/-- Ring coefficient change acts identically on the actual selected set-model category. -/
theorem setContextCoefficientFamily_change (B : Type b) [Category.{bh} B]
    (U : D.ClosedContextFamily) {R S : B} (f : R ⟶ S) (i : J) :
    (D.setContextCoefficientFamily B U).coefficientChange f i =
      𝟭 (Model (Selected.theory (U.val i))) := rfl

end SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations
