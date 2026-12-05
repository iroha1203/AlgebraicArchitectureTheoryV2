import Formal.SHIGURE.Part3.SemanticChanges.OrderedSetContextModels
import Formal.SHIGURE.Part3.SemanticChanges.TheoryRowsReindex
import Formal.SHIGURE.Part3.SemanticChanges.CopyingTheorySemantics
import Formal.SHIGURE.Part1.NameOnlyComposition
import Mathlib.CategoryTheory.Functor.Currying

/-! # Native copying reducts for closed declaration contexts

Required Laws are retained by the actual context-name interpretation. Its
copying pullback is the existing declaration reduct, on structures and arrows.
Native coefficient rows are reused along the supported theory functor.

## Implementation notes

The full context functor takes values in native scheme coefficient functors.
At each context, copyingContextFamily supplies the ring/theory modifications;
at each scheme, copyingContextFamilyAt supplies the context/theory modifications.
The existing global unit and compositor at the actual context interpretation,
identified with the native reduct by contextInterpretation_copying, supply the
context/ring modifications. Thus the same native cells give the three coherent
actions without expanding a product-indexed row into the large copying category.
-/

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.SetTheory

open DeclarationContext

/-- The context-name interpretation retains the required source Laws as well as every primitive name. -/
def contextInterpretation {P : PrimitivePresentation.{u}}
    {U V : DeclarationContext P} (inside : V ≤ U) :
    Interpretation (Selected.theory V) (Selected.theory U) where
  onSort := (Selected.namesOfLE inside).onSort
  translation := (Selected.namesOfLE inside).toTranslation
  total := ((Selected.namesOfLE inside).toInterpretation (T := Selected.theory U)).total
  quantity := ((Selected.namesOfLE inside).toInterpretation (T := Selected.theory U)).quantity
  partialDefined := ((Selected.namesOfLE inside).toInterpretation (T := Selected.theory U)).partialDefined
  definedPartial := ((Selected.namesOfLE inside).toInterpretation (T := Selected.theory U)).definedPartial
  preserves l := by
    let n := Selected.namesOfLE inside
    have required : Derivation (Selected.theory U)
        (n.formula ((Selected.theory V).law l).input)
        (n.formula ((Selected.theory V).law l).conclusion) := by
      change Derivation (Selected.theory U) (n.law ((Selected.theory V).law l)).input
        (n.law ((Selected.theory V).law l)).conclusion
      rw [Selected.namesOfLE_requiredLaw inside l]
      exact .required (Selected.requiredNameOfLE inside l)
    exact .cut (n.formulaComparison (T := Selected.theory U) ((Selected.theory V).law l).input).1
      (.cut required (n.formulaComparison (T := Selected.theory U) ((Selected.theory V).law l).conclusion).2)

/-- Underlying native copying structures are the existing declaration reducts. -/
theorem contextInterpretation_copying_obj {P : PrimitivePresentation.{u}}
    {U V : DeclarationContext P} (inside : V ≤ U) (B : Scheme.{u})
    (A : CopyingTheory.Models (Selected.theory U) B) :
    ((CopyingTheory.pullback (contextInterpretation inside) B).obj A).obj =
      Copying.restrictDeclarations (Selected.namesOfLE inside) A.obj := by
  change ((CopyingTheory.pullback ((Selected.namesOfLE inside).toInterpretation
    (T := Selected.theory U)) B).obj A).obj = _
  exact CopyingTheory.named_pullback_reduct (Selected.namesOfLE inside) A

/-- Equality transport of copying models is equality transport at each native sheaf carrier. -/
private theorem copying_eqToHom_onSort {T : Theory.{u}} {B : Scheme.{u}}
    {A E : CopyingTheory.Models T B} (same : A = E) (s : T.signature.SortType) :
    (eqToHom same).hom.onSort s =
      eqToHom (congrArg (fun M : CopyingTheory.Models T B => M.obj.carrier s) same) := by
  cases same
  rfl

/-- The actual interpretation pullback is the native Part II declaration-restriction functor. -/
theorem contextInterpretation_copying {P : PrimitivePresentation.{u}}
    {U V : DeclarationContext P} (inside : V ≤ U) (B : Scheme.{u}) :
    CopyingTheory.pullback (contextInterpretation inside) B =
      Copying.restrictCopyingPresentation inside B := by
  have objects (A : CopyingTheory.Models (Selected.theory U) B) :
      (CopyingTheory.pullback (contextInterpretation inside) B).obj A =
        (Copying.restrictCopyingPresentation inside B).obj A :=
    ObjectProperty.FullSubcategory.ext (contextInterpretation_copying_obj inside B A)
  refine CategoryTheory.Functor.ext objects ?_
  intro A E f
  apply ObjectProperty.hom_ext
  apply SheafStructure.Hom.ext
  funext s
  change f.hom.onSort ((Selected.namesOfLE inside).onSort s) =
    (eqToHom (objects A)).hom.onSort s ≫
      f.hom.onSort ((Selected.namesOfLE inside).onSort s) ≫
        (eqToHom (objects E).symm).hom.onSort s
  simp only [copying_eqToHom_onSort, eqToHom_refl, Category.id_comp]
  exact (CategoryTheory.Category.comp_id _).symm

/-- Context inclusion is the identity in the actual theory quotient on a reflexive inclusion. -/
theorem contextInterpretation_id {P : PrimitivePresentation.{u}} (U : DeclarationContext P) :
    Theory.ofInterpretation (contextInterpretation (le_refl U)) = 𝟙 (Selected.theory U) := by
  apply (Theory.ofInterpretation_eq_iff _ (Interpretation.identity (Selected.theory U))).2
  refine Interpretation.Equivalent.of_translation rfl (Translation.Equivalent.of_formula ?_)
  intro Γ p
  have named := (SignatureNames.identity (Selected.signature U)).formulaComparison
    (T := Selected.theory U) p
  rw [SignatureNames.formula_identity] at named
  exact (Derivation.Equivalent.of_derivations named.1 named.2).trans
    (Translation.identityFormula_equivalent (T := Selected.theory U) p).symm

/-- Context inclusions compose using the existing actual name-composition comparison. -/
theorem contextInterpretation_comp {P : PrimitivePresentation.{u}}
    {U V W : DeclarationContext P} (inside : V ≤ U) (smaller : W ≤ V) :
    Theory.ofInterpretation (contextInterpretation (smaller.trans inside)) =
      Theory.ofInterpretation (contextInterpretation smaller) ≫
        Theory.ofInterpretation (contextInterpretation inside) := by
  apply (Theory.ofInterpretation_eq_iff _
    ((contextInterpretation inside).comp (contextInterpretation smaller))).2
  have named := SignatureNames.ambientHom_comp (T := Selected.theory U)
    (Selected.namesOfLE inside) (Selected.namesOfLE smaller)
  have comparison := (Theory.ofInterpretation_eq_iff
    (((Selected.namesOfLE inside).comp (Selected.namesOfLE smaller)).toInterpretation
      (T := Selected.theory U))
    (((Selected.namesOfLE inside).toInterpretation (T := Selected.theory U)).comp
      ((Selected.namesOfLE smaller).toInterpretation
        (T := (Selected.signature V).emptyTheory)))).1 named
  exact comparison

/-- The actual selected theories form a covariant functor of declaration contexts. -/
def contextTheory (P : PrimitivePresentation.{u}) : DeclarationContext P ⥤ Theory.{u} where
  obj U := Selected.theory U
  map f := Theory.ofInterpretation (contextInterpretation (leOfHom f))
  map_id U := contextInterpretation_id U
  map_comp f g := contextInterpretation_comp (leOfHom g) (leOfHom f)


/-- The existing declaration/coefficient comparison is a strict native functor square. -/
theorem copying_context_coefficient_square {P : PrimitivePresentation.{u}}
    {U V : DeclarationContext P} (inside : V ≤ U) {B B' : Scheme.{u}} (f : B' ⟶ B) :
    Copying.restrictCopyingPresentation inside B ⋙
        Copying.restrictCopyingCoefficients (Selected.theory V) f =
      Copying.restrictCopyingCoefficients (Selected.theory U) f ⋙
        Copying.restrictCopyingPresentation inside B' := by
  rw [← contextInterpretation_copying inside B, ← contextInterpretation_copying inside B']
  exact CopyingTheory.coefficient_square (contextInterpretation inside) f


namespace ChosenInterpretations

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- Reindex the existing native copying rows at the actual selected theories and supported representatives. -/
def copyingContextRows (U : D.ClosedContextFamily) :=
  CopyingTheory.copyingRows.reindex (D.restrictedTheoryFunctor U.val U.property).op

/-- The coherent copying coefficient family inherits its native unit, composition and interchange cells. -/
def copyingContextFamily (U : D.ClosedContextFamily) :
    CoefficientTheoryFamily Scheme.{u}ᵒᵖ J :=
  CopyingTheory.copyingRows.reindexFamily (D.restrictedTheoryFunctor U.val U.property).op
    CopyingTheory.copyingUnitNatural CopyingTheory.copyingCompNatural

/-- Every declaration square uses the original representative, with compatibility proved from its syntax. -/
theorem copying_model_restriction_square {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {i m : J} (f : i ⟶ m) (B : Scheme.{u}) :
    CopyingTheory.pullback (V.property.representative f).restrictedInterpretation B ⋙
        Copying.restrictCopyingPresentation (inside i) B =
      Copying.restrictCopyingPresentation (inside m) B ⋙
        CopyingTheory.pullback (U.property.representative f).restrictedInterpretation B :=
  CopyingTheory.context_square (B := B) (inside i) (inside m)
    (V.property.representative f).restrictedInterpretation
    (U.property.representative f).restrictedInterpretation
    ((U.property.representative f).nested_sort_square
      (V.property.representative f) (inside i) (inside m))
    ((U.property.representative f).nested_formula_square
      (V.property.representative f) (inside i) (inside m))


/-- The coherent family has the actual native copying fiber at the selected theory. -/
theorem copyingContextFamily_fiber (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) (i : J) :
    (D.copyingContextFamily U).fiber R i =
      Cat.of (CopyingTheory.Models (Selected.theory (U.val i)) R.unop) := rfl

/-- Its theory action is the actual primitive interpretation pullback. -/
theorem copyingContextFamily_theoryPullback (U : D.ClosedContextFamily)
    (R : Scheme.{u}ᵒᵖ) {i m : J} (f : i ⟶ m) :
    (D.copyingContextFamily U).theoryPullback R f =
      CopyingTheory.pullback (U.property.representative f).restrictedInterpretation R.unop := rfl

/-- Its coefficient action is the existing native copying coefficient reduct. -/
theorem copyingContextFamily_coefficientChange (U : D.ClosedContextFamily)
    {R S : Scheme.{u}ᵒᵖ} (f : R ⟶ S) (i : J) :
    (D.copyingContextFamily U).coefficientChange f i =
      Copying.restrictCopyingCoefficients (Selected.theory (U.val i)) f.unop := rfl

/-- The assembled interchange is precisely the native copying coefficient square. -/
theorem copyingContextFamily_interchange (U : D.ClosedContextFamily)
    {R S : Scheme.{u}ᵒᵖ} (f : R ⟶ S) {i m : J} (g : i ⟶ m) :
    HEq ((D.copyingContextFamily U).interchange f g)
      (CopyingTheory.interchange (U.property.representative g).restrictedInterpretation f.unop) :=
  heq_of_eq ((D.copyingContextRows U).readInterchange
    (CopyingTheory.copyingRows.reindex_unitNatural
      (D.restrictedTheoryFunctor U.val U.property).op CopyingTheory.copyingUnitNatural)
    (CopyingTheory.copyingRows.reindex_compNatural
      (D.restrictedTheoryFunctor U.val U.property).op CopyingTheory.copyingCompNatural) f g)

/-- Native copying models at one theory, contravariant in closed context families. -/
def copyingContextModelsAt (i : J) (R : Scheme.{u}ᵒᵖ) :
    D.ClosedContextFamilyᵒᵖ ⥤ Cat.{u+1,u+1} :=
  ((D.contextEvaluation i) ⋙ contextTheory (D.presentation i)).op ⋙
    CopyingTheory.copyingRows.row R

/-- The context functor reads precisely the existing native declaration reduct. -/
theorem copyingContextModelsAt_map (i : J) (R : Scheme.{u}ᵒᵖ)
    {U V : D.ClosedContextFamilyᵒᵖ} (f : U ⟶ V) :
    ((D.copyingContextModelsAt i R).map f).toFunctor =
      Copying.restrictCopyingPresentation ((leOfHom f.unop) i) R.unop :=
  contextInterpretation_copying ((leOfHom f.unop) i) R.unop

/-- Read the same native declaration-restriction map as a bundled Cat arrow. -/
theorem copyingContextModelsAt_map_cat (i : J) (R : Scheme.{u}ᵒᵖ)
    {U V : D.ClosedContextFamilyᵒᵖ} (f : U ⟶ V) :
    (D.copyingContextModelsAt i R).map f =
      (Copying.restrictCopyingPresentation ((leOfHom f.unop) i) R.unop).toCatHom := by
  apply Cat.ext
  exact D.copyingContextModelsAt_map i R f

/-- At a fixed coefficient scheme, a closed family has the native copying model row. -/
def copyingModels (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) : Jᵒᵖ ⥤ Cat.{u+1,u+1} :=
  (D.copyingContextRows U).row R

/-- Native declaration reducts are natural in the original theory arrows. -/
def copyingContextRestriction {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) : D.copyingModels V R ⟶ D.copyingModels U R where
  app i := (Copying.restrictCopyingPresentation (inside i.unop) R.unop).toCatHom
  naturality {X Y} f := by
    apply Cat.ext
    exact D.copying_model_restriction_square inside f.unop R.unop

/-- Actual context reducts have strict identity, inherited from the native theory pullback functor. -/
theorem copyingContextRestriction_id (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) :
    D.copyingContextRestriction (le_refl U) R = 𝟙 (D.copyingModels U R) := by
  apply NatTrans.ext
  funext i
  change (Copying.restrictCopyingPresentation (le_refl (U.val i.unop)) R.unop).toCatHom = 𝟙 _
  have native := (D.copyingContextModelsAt i.unop R).map_id (Opposite.op U)
  simpa only [D.copyingContextModelsAt_map_cat] using native

/-- Composite context reducts are inherited from the same native theory pullback functor. -/
theorem copyingContextRestriction_comp {U V W : D.ClosedContextFamily}
    (inside : V ≤ U) (smaller : W ≤ V) (R : Scheme.{u}ᵒᵖ) :
    D.copyingContextRestriction inside R ≫ D.copyingContextRestriction smaller R =
      D.copyingContextRestriction (smaller.trans inside) R := by
  apply NatTrans.ext
  funext i
  change (Copying.restrictCopyingPresentation (inside i.unop) R.unop).toCatHom ≫
      (Copying.restrictCopyingPresentation (smaller i.unop) R.unop).toCatHom =
    (Copying.restrictCopyingPresentation ((smaller.trans inside) i.unop) R.unop).toCatHom
  have native := (D.copyingContextModelsAt i.unop R).map_comp
    (homOfLE inside).op (homOfLE smaller).op
  simpa only [D.copyingContextModelsAt_map_cat] using native.symm



/-- The actual coefficient functor is natural in native closed-context reducts. -/
def copyingContextCoefficients (i : J) :
    D.ClosedContextFamilyᵒᵖ ⥤ (Scheme.{u}ᵒᵖ ⥤ Cat.{u+1,u+1}) where
  obj U := Copying.copyingCoefficients (Selected.theory (U.unop.val i))
  map {_U _V} h := {
    app R := (Copying.restrictCopyingPresentation ((leOfHom h.unop) i) R.unop).toCatHom
    naturality {_R _S} b := by
      apply Cat.ext
      exact (copying_context_coefficient_square ((leOfHom h.unop) i) b.unop).symm }
  map_id U := by
    apply NatTrans.ext
    funext R
    exact NatTrans.congr_app (D.copyingContextRestriction_id U.unop R) (op i)
  map_comp f g := by
    apply NatTrans.ext
    funext R
    exact (NatTrans.congr_app
      (D.copyingContextRestriction_comp (leOfHom f.unop) (leOfHom g.unop) R) (op i)).symm

/-- Fixed-scheme context rows reuse the actual native context functors and original theory arrows. -/
def copyingContextRowsAt (R : Scheme.{u}ᵒᵖ) : TheoryRows D.ClosedContextFamilyᵒᵖ Jᵒᵖ where
  coeff i := (D.copyingContextModelsAt i.unop R).toPseudoFunctor'
  pull U {_X _Y} f := (D.copyingModels U.unop R).map f
  pull_id U i := (D.copyingModels U.unop R).map_id i
  pull_comp U {_X _Y _Z} f g := (D.copyingModels U.unop R).map_comp f g
  square {U V} e {X Y} f := by
    change (D.copyingModels U.unop R).map f ≫ (D.copyingContextModelsAt Y.unop R).map e =
      (D.copyingContextModelsAt X.unop R).map e ≫ (D.copyingModels V.unop R).map f
    rw [D.copyingContextModelsAt_map_cat, D.copyingContextModelsAt_map_cat]
    exact (D.copyingContextRestriction (leOfHom e.unop) R).naturality f

/-- Context units use the identity of the original native context model functor. -/
theorem copyingContextRowsAt_unitNatural (R : Scheme.{u}ᵒᵖ) (U : D.ClosedContextFamilyᵒᵖ) :
    (D.copyingContextRowsAt R).UnitNatural U := by
  intro X Y f
  unfold TheoryRows.UnitAt
  simp only [copyingContextRowsAt, Functor.toPseudoFunctor'_mapId, eqToIso.hom,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- Context composition is the existing native functor's composition comparison. -/
theorem copyingContextRowsAt_compNatural (R : Scheme.{u}ᵒᵖ)
    {U V W : D.ClosedContextFamilyᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) :
    (D.copyingContextRowsAt R).CompNatural f g := by
  intro X Y i
  unfold TheoryRows.CompAt
  simp only [copyingContextRowsAt, Functor.toPseudoFunctor'_mapComp, eqToIso.hom,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- At every scheme the coherent context/theory family acts on native copying models and all arrows. -/
def copyingContextFamilyAt (R : Scheme.{u}ᵒᵖ) :
    CoefficientTheoryFamily D.ClosedContextFamilyᵒᵖ J :=
  (D.copyingContextRowsAt R).assemble (D.copyingContextRowsAt_unitNatural R)
    (D.copyingContextRowsAt_compNatural R)

/-- Context change is the original Part II declaration reduct on all native models and arrows. -/
theorem copyingContextFamilyAt_change {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) (i : J) :
    (D.copyingContextFamilyAt R).coefficientChange (homOfLE inside).op i =
      Copying.restrictCopyingPresentation (inside i) R.unop := by
  change ((D.copyingContextModelsAt i R).map (homOfLE inside).op).toFunctor = _
  exact D.copyingContextModelsAt_map i R (homOfLE inside).op

/-- The native copying context change has the selected model rows as explicit
endpoints, shared by the interchange and the action on total state arrows. -/
def copyingContextChange {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) :
    (D.copyingModels V R).toPseudoFunctor' ⟶ (D.copyingModels U R).toPseudoFunctor' :=
  (D.copyingContextRowsAt R).change (homOfLE inside).op

/-- Every component is the entire native declaration-restriction functor,
including all copying models and every model map. -/
theorem copyingContextChange_app {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) (i : J) :
    ((D.copyingContextChange inside R).app (.mk (op i))).toFunctor =
      Copying.restrictCopyingPresentation (inside i) R.unop := by
  change ((D.copyingContextModelsAt i R).map (homOfLE inside).op).toFunctor = _
  exact D.copyingContextModelsAt_map i R (homOfLE inside).op

/-- The actual context/theory interchange is the naturality cell of the same
native copying context change used on every total state arrow. -/
def copyingContextInterchange {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) {i m : J} (f : i ⟶ m) :=
  Cat.Hom.toNatIso ((D.copyingContextChange inside R).naturality f.op.toLoc)

/-- The coefficient family uses precisely the native context/theory cell. -/
theorem copyingContextFamilyAt_interchange {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) {i m : J} (f : i ⟶ m) :
    (D.copyingContextFamilyAt R).interchange (homOfLE inside).op f =
      D.copyingContextInterchange inside R f :=
  ((D.copyingContextRowsAt R).readInterchange (D.copyingContextRowsAt_unitNatural R)
    (D.copyingContextRowsAt_compNatural R) (homOfLE inside).op f).trans
      (TheoryRows.natIso_transport
        ((D.copyingContextRowsAt R).square (homOfLE inside).op f.op)).symm

/-- The context/ring unit modification is the global native copying modification at the actual context interpretation. -/
theorem copyingContext_coefficientUnit {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (i : J) (R : Scheme.{u}ᵒᵖ) :
    CopyingTheory.copyingRows.UnitAt R
      (Theory.ofInterpretation (contextInterpretation (inside i))).op :=
  CopyingTheory.copyingUnitNatural R _

/-- The context/ring compositor is the same global modification at the original context-inclusion arrow. -/
theorem copyingContext_coefficientComposition {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (i : J) {R S T : Scheme.{u}ᵒᵖ} (f : R ⟶ S) (g : S ⟶ T) :
    CopyingTheory.copyingRows.CompAt f g
      (Theory.ofInterpretation (contextInterpretation (inside i))).op :=
  CopyingTheory.copyingCompNatural f g _

/-- Context restriction acts on the existing native total categories and all theory-changing state maps. -/
def copyingContextModelRestriction {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) :
    TotalCategory (D.copyingModels V R).toPseudoFunctor' ⥤
      TotalCategory (D.copyingModels U R).toPseudoFunctor' :=
  Pseudofunctor.CoGrothendieck.map
    (F := (D.copyingModels V R).toPseudoFunctor') (G := (D.copyingModels U R).toPseudoFunctor')
    (D.copyingContextChange inside R)

/-- The abstract total map retains the index and applies its actual component to the entire state object. -/
private theorem copyingTotalMap_obj {F G : TheorySemantics.{j,h,u+1,u+1} J}
    (a : F ⟶ G) (M : TotalCategory F) :
    (Pseudofunctor.CoGrothendieck.map a).obj M =
      { base := M.base, fiber := (a.app (.mk (op M.base))).toFunctor.obj M.fiber } := rfl

/-- The abstract total map appends its constructed naturality cell to each original state arrow. -/
private theorem copyingTotalMap_state {F G : TheorySemantics.{j,h,u+1,u+1} J}
    (a : F ⟶ G) {M N : TotalCategory F} (f : M ⟶ N) :
    HEq ((Pseudofunctor.CoGrothendieck.map a).map f).fiber
      (@CategoryStruct.comp (G.obj (.mk (op M.base)))
        (G.obj (.mk (op M.base))).str.toCategoryStruct _ _ _
        ((a.app (.mk (op M.base))).toFunctor.map f.fiber)
        ((Cat.Hom.toNatIso (a.naturality f.base.op.toLoc)).hom.app N.fiber)) := HEq.rfl

/-- Total context restriction keeps the original index and the whole native declaration reduct. -/
theorem copyingContextModelRestriction_obj {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) (M : TotalCategory (D.copyingModels V R).toPseudoFunctor') :
    (D.copyingContextModelRestriction inside R).obj M =
      { base := M.base, fiber := (Copying.restrictCopyingPresentation (inside M.base) R.unop).obj M.fiber } := by
  have native := copyingTotalMap_obj (D.copyingContextChange inside R) M
  rw [D.copyingContextChange_app] at native
  exact native

/-- Every native state arrow is restricted and composed with the actual assembled context/theory interchange.
The cell is `copyingContextInterchange`; `copyingContextChange_app` identifies
the whole component functor with the native declaration reduct. -/
theorem copyingContextModelRestriction_state {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) {M N : TotalCategory (D.copyingModels V R).toPseudoFunctor'} (f : M ⟶ N) :
    HEq ((D.copyingContextModelRestriction inside R).map f).fiber
      (@CategoryStruct.comp
        ((D.copyingModels U R).toPseudoFunctor'.obj (.mk (op M.base)))
        ((D.copyingModels U R).toPseudoFunctor'.obj (.mk (op M.base))).str.toCategoryStruct
        _ _ _
        (((D.copyingContextChange inside R).app (.mk (op M.base))).toFunctor.map f.fiber)
        ((Cat.Hom.toNatIso
          ((D.copyingContextChange inside R).naturality f.base.op.toLoc)).hom.app N.fiber)) :=
  copyingTotalMap_state (D.copyingContextChange inside R) f

end ChosenInterpretations
end SHIGURE.SemanticChanges.SetTheory
