import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationDegree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalPolynomialContextFamily

/-! # Actual scheme polynomial families on the original declaration contexts

The existing SEM-C context and supported-theory functors reindex the actual
scheme coefficient rows. Original required Laws, replacement terms and proof
trees remain those of the selected representative. Native model evaluation
recovers the whole original declaration reduct. All sheaf arrows retain their
selected raw components, including shared identities and complete fixed reducts.
-/

universe u j h
noncomputable section
namespace SHIGURE.PolynomialRealizations.SheafContextFamilies

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges DeclarationContext
open LocallyFreePolynomialModels

variable {P Q : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
  {X Y : Scheme.{u}}

/-- Declaration restriction is the actual all-model interpretation functor of the original context names. -/
def contextRestrictionFunctor {U V : DeclarationContext P} (inside : U ≤ V) :
    LocallyFreePolynomialModels X (Selected.theory V) ⥤ LocallyFreePolynomialModels X (Selected.theory U) :=
  LocallyFreePolynomialModels.interpretationPullbackFunctor (SetTheory.contextInterpretation inside)

/-- Every original test recovers the complete typed-name reduct of the original native structure. -/
theorem contextRestriction_nativeStructure {U V : DeclarationContext P} (inside : U ≤ V)
    (A : LocallyFreePolynomialModels X (Selected.theory V)) (W : Scheme.{u}) (g : W ⟶ X) :
    (((contextRestrictionFunctor inside).obj A).toModel W g).obj =
      (Selected.namesOfLE inside).restrict (A.toModel W g).obj := by
  exact (congrArg (fun M : Model (Selected.theory U) => M.obj)
    (A.interpretationPullback_toModel (SetTheory.contextInterpretation inside) W g)).trans
      (ContextFamilies.contextInterpretation_native inside (A.toModel W g))

/-- Original selected required Laws survive as the whole original Part I declaration model. -/
theorem contextRestriction_native {U V : DeclarationContext P} (inside : U ≤ V)
    (A : LocallyFreePolynomialModels X (Selected.theory V)) (W : Scheme.{u}) (g : W ⟶ X) :
    ((contextRestrictionFunctor inside).obj A).toModel W g =
      (Selected.modelRestriction inside).obj (A.toModel W g) := by
  rw [← Copying.restrictNativePresentation_eq inside]
  apply ObjectProperty.FullSubcategory.ext
  exact contextRestriction_nativeStructure inside A W g

/-- All arbitrary sheaf maps retain their complete original component at every selected sort. -/
@[simp] theorem contextRestrictionFunctor_map_onSort {U V : DeclarationContext P} (inside : U ≤ V)
    {A B : LocallyFreePolynomialModels X (Selected.theory V)} (H : A ⟶ B) (s) :
    ((contextRestrictionFunctor inside).map H).onSort s = H.onSort ((Selected.namesOfLE inside).onSort s) := rfl

/-- Actual declaration restriction commutes with arbitrary scheme coefficient change on whole objects and maps. -/
theorem contextRestriction_scheme_square {U V : DeclarationContext P} (inside : U ≤ V) (f : Y ⟶ X) :
    contextRestrictionFunctor (X := X) inside ⋙ pullbackFunctor f =
      pullbackFunctor f ⋙ contextRestrictionFunctor inside :=
  LocallyFreePolynomialModels.interpretation_coefficient_square f (SetTheory.contextInterpretation inside)

/-- Shared identities survive selection in the actual sheaf category, without invertibility on other sorts. -/
theorem contextRestriction_shared_identity {U V : DeclarationContext P} (inside : U ≤ V)
    {A : LocallyFreePolynomialModels X (Selected.theory V)} (H : A ⟶ A)
    (shared : Set (Selected.SortName V)) (fixes : ∀ s ∈ shared, H.onSort s = 𝟙 _)
    (s : Selected.SortName U) (kept : (Selected.namesOfLE inside).onSort s ∈ shared) :
    ((contextRestrictionFunctor inside).map H).onSort s = 𝟙 _ :=
  fixes ((Selected.namesOfLE inside).onSort s) kept

/-- Restricting a fixed vocabulary retains its entire native reduct, including every original primitive. -/
theorem contextRestriction_fixed_reduct {K : Signature.{u}} {U V : DeclarationContext P}
    (inside : U ≤ V) (fixed : SignatureNames K (Selected.signature U))
    (A : LocallyFreePolynomialModels X (Selected.theory V)) (W : Scheme.{u}) (g : W ⟶ X) :
    fixed.restrict (((contextRestrictionFunctor inside).obj A).toModel W g).obj =
      ((Selected.namesOfLE inside).comp fixed).restrict (A.toModel W g).obj := by
  rw [contextRestriction_nativeStructure]
  exact (SignatureNames.restrict_comp (Selected.namesOfLE inside) fixed (A.toModel W g).obj).symm

/-- Every prescribed whole fixed reduct has exactly the same all-test condition before and after declaration selection. -/
theorem contextRestriction_fixed_reduct_iff {K : Signature.{u}} {U V : DeclarationContext P}
    (inside : U ≤ V) (fixed : SignatureNames K (Selected.signature U))
    (A : LocallyFreePolynomialModels X (Selected.theory V)) (data : ∀ (W : Scheme.{u}) (_ : W ⟶ X), Structure K) :
    (∀ W g, fixed.restrict (((contextRestrictionFunctor inside).obj A).toModel W g).obj = data W g) ↔
      ∀ W g, ((Selected.namesOfLE inside).comp fixed).restrict (A.toModel W g).obj = data W g := by
  constructor
  · intro same W g
    rw [← contextRestriction_fixed_reduct inside fixed A W g]
    exact same W g
  · intro same W g
    rw [contextRestriction_fixed_reduct inside fixed A W g]
    exact same W g

/-- The full original context order acts through the existing literal selected-theory functor. -/
def contextModels (P : PrimitivePresentation.{u})
    [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial] (X : Scheme.{u}) :
    (DeclarationContext P)ᵒᵖ ⥤ Cat.{u,u+1} :=
  (ContextFamilies.contextTheory P).op ⋙ LocallyFreePolynomialModels.PolynomialTheory.modelSemantics X

/-- The actual context-order arrow is the complete declaration pullback on every original model and sheaf map. -/
theorem contextModels_map {U V : (DeclarationContext P)ᵒᵖ} (f : U ⟶ V) :
    ((contextModels P X).map f).toFunctor = contextRestrictionFunctor (leOfHom f.unop) := rfl

/-- Reindex the actual native scheme coefficient rows along the original context functor. -/
def contextCoefficientFamily (P : PrimitivePresentation.{u})
    [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial] :
    CoefficientTheoryFamily Scheme.{u}ᵒᵖ (DeclarationContext P) :=
  schemeRows.reindexFamily (ContextFamilies.contextTheory P).op scheme_unit_natural scheme_comp_natural

/-- Native context fibers keep every actual independent locally free model and its original rank labels. -/
@[simp] theorem contextCoefficientFamily_fiber (X : Scheme.{u}ᵒᵖ) (U : DeclarationContext P) :
    (contextCoefficientFamily P).fiber X U =
      Cat.of (LocallyFreePolynomialModels X.unop (Selected.theory U)) := rfl

/-- The reindexed family uses precisely the original context interpretation. -/
@[simp] theorem contextCoefficientFamily_theoryPullback (X : Scheme.{u}ᵒᵖ)
    {U V : DeclarationContext P} (inside : U ≤ V) :
    (contextCoefficientFamily P).theoryPullback X (homOfLE inside) =
      contextRestrictionFunctor (X := X.unop) inside := rfl

/-- Context/scheme interchange is the same actual native cell of the global model family. -/
theorem contextCoefficientFamily_interchange {X Y : Scheme.{u}ᵒᵖ} (f : X ⟶ Y)
    {U V : DeclarationContext P} (inside : U ≤ V) :
    (contextCoefficientFamily P).interchange f (homOfLE inside) =
      schemeCoefficientFamily.interchange f ((ContextFamilies.contextTheory P).map (homOfLE inside)) :=
  (((schemeRows.reindex (ContextFamilies.contextTheory P).op).readInterchange
    (schemeRows.reindex_unitNatural (ContextFamilies.contextTheory P).op scheme_unit_natural)
    (schemeRows.reindex_compNatural (ContextFamilies.contextTheory P).op scheme_comp_natural) f (homOfLE inside))).trans
      (schemeRows.readInterchange scheme_unit_natural scheme_comp_natural f
        ((ContextFamilies.contextTheory P).map (homOfLE inside))).symm

/-- The actual context-name arrow satisfies the existing native scheme-unit modification square. -/
theorem context_coefficientUnit {U V : DeclarationContext P} (inside : U ≤ V) (X : Scheme.{u}ᵒᵖ) :
    schemeRows.UnitAt X ((ContextFamilies.contextTheory P).map (homOfLE inside)).op :=
  scheme_unit_natural X _

/-- Its scheme tower is the same actual native module-composition modification square. -/
theorem context_coefficientComposition {U V : DeclarationContext P} (inside : U ≤ V)
    {X Y Z : Scheme.{u}ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    schemeRows.CompAt f g ((ContextFamilies.contextTheory P).map (homOfLE inside)).op :=
  scheme_comp_natural f g _

section Supported

variable {I : Interpretation P.theory Q.theory}
  {U Ub : DeclarationContext P} {V Vb : DeclarationContext Q}

/-- Original representative/tree supports produce the whole actual independent context square. -/
theorem supported_context_square (small : SetTheory.RepresentativeSupported I U V)
    (large : SetTheory.RepresentativeSupported I Ub Vb) (hU : U ≤ Ub) (hV : V ≤ Vb) :
    LocallyFreePolynomialModels.interpretationPullbackFunctor (X := X) large.restrictedInterpretation ⋙
        contextRestrictionFunctor hU =
      contextRestrictionFunctor hV ⋙
        LocallyFreePolynomialModels.interpretationPullbackFunctor small.restrictedInterpretation := by
  let F := LocallyFreePolynomialModels.interpretationPullbackFunctor (X := X) large.restrictedInterpretation ⋙
    contextRestrictionFunctor hU
  let G := contextRestrictionFunctor (X := X) hV ⋙
    LocallyFreePolynomialModels.interpretationPullbackFunctor small.restrictedInterpretation
  have objects (A : LocallyFreePolynomialModels X (Selected.theory Vb)) : F.obj A = G.obj A := by
    apply object_ext (A := F.obj A) (B := G.obj A)
      (funext (fun s => congrArg A.1 (small.nested_sort_square large hU hV s)))
    apply str_eq_of_toModel_eq (A := F.obj A) (B := G.obj A)
      (funext (fun s => congrArg A.str.carrier (small.nested_sort_square large hU hV s)))
    intro W g
    have native := congrArg
      (fun L : Model (Selected.theory Vb) ⥤ Model (Selected.theory U) => L.obj (A.toModel W g))
      (supportedInterpretation_model_context_square small large hU hV)
    change (((contextRestrictionFunctor hU).obj (A.interpretationPullback large.restrictedInterpretation)).toModel W g) =
      (((contextRestrictionFunctor hV).obj A).interpretationPullback small.restrictedInterpretation).toModel W g
    rw [contextRestriction_native, LocallyFreePolynomialModels.interpretationPullback_toModel,
      LocallyFreePolynomialModels.interpretationPullback_toModel, contextRestriction_native]
    exact native
  refine CategoryTheory.Functor.ext objects ?_
  intro A B H
  apply Hom.ext
  funext s
  simp only [Functor.comp_map, comp_onSort, eqToHom_onSort, contextRestrictionFunctor_map_onSort,
    LocallyFreePolynomialModels.interpretationPullbackFunctor_map_onSort,
    eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

end Supported

section Chosen

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Keep the original admissible context family and all original chosen representative indices. -/
def chosenCoefficientFamily (C : D.ClosedContextFamily) : CoefficientTheoryFamily Scheme.{u}ᵒᵖ J :=
  schemeRows.reindexFamily (ContextFamilies.chosenTheory D C).op scheme_unit_natural scheme_comp_natural

/-- All independent selected locally free models occur in the actual scheme fiber. -/
@[simp] theorem chosenCoefficientFamily_fiber (C : D.ClosedContextFamily) (X : Scheme.{u}ᵒᵖ) (i : J) :
    (chosenCoefficientFamily D C).fiber X i =
      Cat.of (LocallyFreePolynomialModels X.unop (Selected.theory (C.val i))) := rfl

/-- The actual chosen original representative acts on every selected model and sheaf arrow. -/
@[simp] theorem chosenCoefficientFamily_theoryPullback (C : D.ClosedContextFamily) (X : Scheme.{u}ᵒᵖ)
    {i t : J} (f : i ⟶ t) :
    (chosenCoefficientFamily D C).theoryPullback X f =
      LocallyFreePolynomialModels.interpretationPullbackFunctor
        (C.property.representative f).restrictedInterpretation := rfl

/-- The actual native theory row at one closed family of original supported contexts. -/
def chosenModels (C : D.ClosedContextFamily) (X : Scheme.{u}) : Jᵒᵖ ⥤ Cat.{u,u+1} :=
  (ContextFamilies.chosenTheory D C).op ⋙ LocallyFreePolynomialModels.PolynomialTheory.modelSemantics X

/-- Original chosen supports supply naturality on whole models and every arbitrary sheaf arrow. -/
theorem chosenRepresentative_context_square {C E : D.ClosedContextFamily} (inside : C ≤ E)
    {i t : J} (f : i ⟶ t) :
    LocallyFreePolynomialModels.interpretationPullbackFunctor (X := X)
        (E.property.representative f).restrictedInterpretation ⋙ contextRestrictionFunctor (inside i) =
      contextRestrictionFunctor (inside t) ⋙ LocallyFreePolynomialModels.interpretationPullbackFunctor
        (C.property.representative f).restrictedInterpretation :=
  supported_context_square (C.property.representative f) (E.property.representative f) (inside i) (inside t)

/-- At every original theory index the existing closed-context order acts by complete native reducts. -/
def contextModelsAt (i : J) (X : Scheme.{u}) : D.ClosedContextFamilyᵒᵖ ⥤ Cat.{u,u+1} :=
  (D.contextEvaluation i).op ⋙ contextModels (D.presentation i) X

/-- Whole native context restriction is natural in the original chosen theory action. -/
def chosenContextRestriction {C E : D.ClosedContextFamily} (inside : C ≤ E) :
    chosenModels D E X ⟶ chosenModels D C X where
  app i := (contextRestrictionFunctor (inside i.unop)).toCatHom
  naturality {_X _Y} f := Cat.ext (chosenRepresentative_context_square D inside f.unop)

/-- Original context identity is the identity transformation of the same actual native context functor. -/
theorem chosenContextRestriction_id (C : D.ClosedContextFamily) :
    chosenContextRestriction (X := X) D (le_refl C) = 𝟙 (chosenModels D C X) := by
  apply NatTrans.ext
  funext i
  exact (contextModelsAt D i.unop X).map_id (op C)

/-- Successive original context restrictions retain the actual native tower. -/
theorem chosenContextRestriction_comp {C E F : D.ClosedContextFamily}
    (inside : E ≤ C) (smaller : F ≤ E) :
    chosenContextRestriction (X := X) D inside ≫ chosenContextRestriction D smaller =
      chosenContextRestriction D (smaller.trans inside) := by
  apply NatTrans.ext
  funext i
  exact ((contextModelsAt D i.unop X).map_comp (homOfLE inside).op (homOfLE smaller).op).symm

/-- Context/theory rows reuse the actual ordinary context functors at a fixed scheme. -/
def chosenContextRows (X : Scheme.{u}) : TheoryRows D.ClosedContextFamilyᵒᵖ Jᵒᵖ where
  coeff i := (contextModelsAt D i.unop X).toPseudoFunctor'
  pull C {_X _Y} f := (chosenModels D C.unop X).map f
  pull_id C i := (chosenModels D C.unop X).map_id i
  pull_comp C {_X _Y _Z} f g := (chosenModels D C.unop X).map_comp f g
  square {_C _E} e {_X _Y} f := (chosenContextRestriction (X := X) D (leOfHom e.unop)).naturality f

/-- Only these ordinary context-order unit cells are equality transports; scheme unit cells remain native. -/
theorem chosen_context_unit_natural (X : Scheme.{u}) (C : D.ClosedContextFamilyᵒᵖ) :
    (chosenContextRows D X).UnitNatural C := by
  apply (chosenContextRows D X).unitOfTransport C
  intro i
  exact ⟨(contextModelsAt D i.unop X).map_id C, rfl⟩

/-- Ordinary context composition supplies the modification for its actual row assembler. -/
theorem chosen_context_comp_natural (X : Scheme.{u}) {C E F : D.ClosedContextFamilyᵒᵖ}
    (f : C ⟶ E) (g : E ⟶ F) : (chosenContextRows D X).CompNatural f g := by
  apply (chosenContextRows D X).compOfTransport f g
  intro i
  exact ⟨(contextModelsAt D i.unop X).map_comp f g, rfl⟩

/-- All admissible context/theory units, towers and interchange cells use the same actual native rows. -/
def chosenContextFamily (X : Scheme.{u}) : CoefficientTheoryFamily D.ClosedContextFamilyᵒᵖ J :=
  (chosenContextRows D X).assemble (chosen_context_unit_natural D X) (chosen_context_comp_natural D X)

/-- The assembled context change is the entire actual declaration-restriction functor. -/
@[simp] theorem chosenContextFamily_change {C E : D.ClosedContextFamily} (inside : C ≤ E) (i : J) :
    (chosenContextFamily D X).coefficientChange (homOfLE inside).op i = contextRestrictionFunctor (inside i) := rfl

/-- The actual unrestricted family has exactly the independent original replacement-term degree condition. -/
theorem chosenCoefficientFamily_degree_iff (C : D.ClosedContextFamily) (X : Scheme.{u}ᵒᵖ)
    {i t : J} (f : i ⟶ t) (A : LocallyFreePolynomialModels X.unop (Selected.theory (C.val t)))
    (d : SheafPolynomialDegreeBounds (Selected.signature (C.val i))) :
    (((chosenCoefficientFamily D C).theoryPullback X f).obj A).str.HasDegreeBounds d ↔
      SheafTranslationDegreeAt (C.property.representative f).restrictedInterpretation A d := by
  rw [chosenCoefficientFamily_theoryPullback]
  exact LocallyFreePolynomialModels.interpretationPullback_hasDegreeBounds_iff
    (X := X.unop) (S := Selected.theory (C.val i)) (T := Selected.theory (C.val t))
    (C.property.representative f).restrictedInterpretation A d

end Chosen
end SHIGURE.PolynomialRealizations.SheafContextFamilies
