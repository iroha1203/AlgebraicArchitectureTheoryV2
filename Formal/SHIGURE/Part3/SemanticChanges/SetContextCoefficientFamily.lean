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
  pull U {_X _Y} f := (D.models U.unop).map f
  pull_id U i := (D.models U.unop).map_id i
  pull_comp U {_X _Y _Z} f g := (D.models U.unop).map_comp f g
  square {_U _V} h {_X _Y} f := (D.contextRestriction (leOfHom h.unop)).naturality f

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

/-- Promote an ordinary commuting model square to a strong transformation without expanding a row record. -/
private def totalRowChange {F G : Jᵒᵖ ⥤ Cat.{u,u+1}} (a : F ⟶ G) :
    F.toPseudoFunctor' ⟶ G.toPseudoFunctor' where
  app X := a.app X.as
  naturality i := eqToIso (a.naturality i.as)
  naturality_naturality θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    have same : θ = 𝟙 _ := Subsingleton.elim _ _
    rw [same]
    simp
  naturality_id X := by
    simp only [Functor.toPseudoFunctor'_mapId, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom,
      eqToHom_whiskerRight, eqToHom_trans]
  naturality_comp i k := by
    simp only [Functor.toPseudoFunctor'_mapComp, Strict.associator_eqToIso,
      eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- Restrict actual total objects and all theory-changing state maps along a closed context inclusion. -/
def contextModelRestriction {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    TotalCategory (D.models V).toPseudoFunctor' ⥤
      TotalCategory (D.models U).toPseudoFunctor' :=
  Pseudofunctor.CoGrothendieck.map
    (F := (D.models V).toPseudoFunctor') (G := (D.models U).toPseudoFunctor')
    (totalRowChange (D.contextRestriction inside))

/-- Total context restriction keeps the same original theory index. -/
private theorem totalMap_base {F G : TheorySemantics.{j,h,u+1,u} J}
    (a : F ⟶ G) (A : TotalCategory F) :
    ((Pseudofunctor.CoGrothendieck.map a).obj A).base = A.base := rfl

/-- The whole mapped object records its unchanged base and actual abstract component together. -/
private theorem totalMap_obj {F G : TheorySemantics.{j,h,u+1,u} J}
    (a : F ⟶ G) (A : TotalCategory F) :
    (Pseudofunctor.CoGrothendieck.map a).obj A =
      { base := A.base, fiber := (a.app (.mk (op A.base))).toFunctor.obj A.fiber } := rfl

/-- A general total-category map evaluates its abstract component at the original state object. -/
private theorem totalMap_fiber {F G : TheorySemantics.{j,h,u+1,u} J}
    (a : F ⟶ G) (A : TotalCategory F) :
    ((Pseudofunctor.CoGrothendieck.map a).obj A).fiber =
      (a.app (.mk (op A.base))).toFunctor.obj A.fiber := rfl

/-- An abstract total-category map transports a state arrow and appends its strong naturality component. -/
private theorem totalMap_state {F G : TheorySemantics.{j,h,u+1,u} J}
    (a : F ⟶ G) {A E : TotalCategory F} (f : A ⟶ E) :
    ((Pseudofunctor.CoGrothendieck.map a).map f).fiber =
      (a.app (.mk (op A.base))).toFunctor.map f.fiber ≫
        (a.naturality f.base.op.toLoc).hom.toNatTrans.app E.fiber := rfl

/-- Total context restriction keeps the same original theory index. -/
@[simp] theorem contextModelRestriction_base {U V : D.ClosedContextFamily}
    (inside : U ≤ V) (A : TotalCategory (D.models V).toPseudoFunctor') :
    ((D.contextModelRestriction inside).obj A).base = A.base :=
  totalMap_base (F := (D.models V).toPseudoFunctor') (G := (D.models U).toPseudoFunctor')
    (totalRowChange (D.contextRestriction inside)) A

/-- Its state object is the actual native declaration reduct of the original model. -/
theorem contextModelRestriction_obj {U V : D.ClosedContextFamily}
    (inside : U ≤ V) (A : TotalCategory (D.models V).toPseudoFunctor') :
    (D.contextModelRestriction inside).obj A =
      { base := A.base, fiber := (Selected.modelRestriction (inside A.base)).obj A.fiber } :=
  totalMap_obj (F := (D.models V).toPseudoFunctor') (G := (D.models U).toPseudoFunctor')
    (totalRowChange (D.contextRestriction inside)) A

/-- The dependent state object is the actual native declaration reduct at the same base. -/
theorem contextModelRestriction_fiber {U V : D.ClosedContextFamily}
    (inside : U ≤ V) (A : TotalCategory (D.models V).toPseudoFunctor') :
    HEq ((D.contextModelRestriction inside).obj A).fiber
      ((Selected.modelRestriction (inside A.base)).obj A.fiber) :=
  heq_of_eq (totalMap_fiber (F := (D.models V).toPseudoFunctor') (G := (D.models U).toPseudoFunctor')
    (totalRowChange (D.contextRestriction inside)) A)

/-- The total state arrow is the native reduct followed by the constructed context/theory interchange. -/
theorem contextModelRestriction_state {U V : D.ClosedContextFamily}
    (inside : U ≤ V) {A E : TotalCategory (D.models V).toPseudoFunctor'} (f : A ⟶ E) :
    HEq ((D.contextModelRestriction inside).map f).fiber
      ((Selected.modelRestriction (inside A.base)).map f.fiber ≫
        (D.contextCoefficientFamily.interchange (homOfLE inside).op f.base).hom.app E.fiber) :=
  heq_of_eq (totalMap_state (F := (D.models V).toPseudoFunctor') (G := (D.models U).toPseudoFunctor')
    (totalRowChange (D.contextRestriction inside)) f)

/-- Independent ring coefficients retain the native set model row and identity coefficient action. -/
def setContextCoefficientFamily (B : Type b) [Category.{bh} B] (U : D.ClosedContextFamily) :
    CoefficientTheoryFamily B J := constantCoefficientFamily B (D.models U).toPseudoFunctor'

/-- Ring coefficient change acts identically on the actual selected set-model category. -/
theorem setContextCoefficientFamily_change (B : Type b) [Category.{bh} B]
    (U : D.ClosedContextFamily) {R S : B} (f : R ⟶ S) (i : J) :
    (D.setContextCoefficientFamily B U).coefficientChange f i =
      𝟭 (Model (Selected.theory (U.val i))) := rfl

end SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations
