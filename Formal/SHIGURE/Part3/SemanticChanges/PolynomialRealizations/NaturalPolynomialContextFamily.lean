import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalCoefficientFamily
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationCoherence
import Formal.SHIGURE.Part3.SemanticChanges.CopyingChosenContextAdapter
import Formal.SHIGURE.Part1.NameOnlyModelReadout

/-! # Actual polynomial model families on the original supported contexts

Setting 7.1's original declaration contexts and chosen representative supports
act on the sigma of ranks and independent natural models. The polynomial theory
functors are literal full-subcategory lifts of the existing SEM-C functors.
Native coefficient rows are reused by `TheoryRows.reindexFamily`.

## Implementation notes

The model readout identifies the whole natural declaration reduct, not merely
its primitive coefficients. The chosen-context square uses the original SEM-C
supported representative and the existing whole natural-model square. All ring
and context unit/composition cells come from the same actual row assembler.
No new closure condition or realization-mode record is introduced.
-/

universe u j h
noncomputable section

namespace SHIGURE.PolynomialRealizations.ContextFamilies

open CategoryTheory Opposite SemanticChanges DeclarationContext

variable {P : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]

/-- Lift the existing actual context-inclusion theory functor to the polynomial vocabulary subcategory. -/
def contextTheory (P : PrimitivePresentation.{u})
    [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial] :
    DeclarationContext P ⥤ PolynomialTheory.{u} where
  obj U := ⟨Selected.theory U, inferInstance, inferInstance⟩
  map f := ObjectProperty.homMk ((SetTheory.contextTheory P).map f)
  map_id U := ObjectProperty.hom_ext _ ((SetTheory.contextTheory P).map_id U)
  map_comp f g := ObjectProperty.hom_ext _ ((SetTheory.contextTheory P).map_comp f g)

omit [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial] in
/-- Native named readout of the very same actual context interpretation, including retained required Laws. -/
theorem contextInterpretation_native {U V : DeclarationContext P} (inside : U ≤ V)
    (A : Model (Selected.theory V)) :
    (((SetTheory.contextInterpretation inside).pullback).obj A).obj =
      (Selected.namesOfLE inside).restrict A.obj := by
  change ((((Selected.namesOfLE inside).toInterpretation (T := Selected.theory V)).pullback).obj A).obj = _
  exact (Selected.namesOfLE inside).toInterpretation_pullback_obj_restrict A

variable {R : Type u} [CommRing R]

/-- Context restriction is the actual polynomial-theory pullback of the original context-inclusion interpretation. -/
def contextRestrictionFunctor {U V : DeclarationContext P} (inside : U ≤ V) :
    NaturalModels R (Selected.theory V) ⥤ NaturalModels R (Selected.theory U) :=
  interpretationPullbackFunctor (SetTheory.contextInterpretation inside)

/-- The whole sigma object is precisely the previous native natural-model reduct, with its original rank family. -/
theorem contextRestrictionFunctor_obj {U V : DeclarationContext P} (inside : U ≤ V)
    (A : NaturalModels R (Selected.theory V)) :
    (contextRestrictionFunctor inside).obj A =
      ⟨A.1 ∘ (Selected.namesOfLE inside).onSort, A.2.contextRestrict inside⟩ := by
  have models : A.2.interpretationPullback (SetTheory.contextInterpretation inside) =
      A.2.contextRestrict inside := by
    apply Subtype.ext
    apply NaturalStructure.eq_of_toStructure_eq
    intro K inst alg
    change ((A.2.interpretationPullback (SetTheory.contextInterpretation inside)).evaluate K).obj =
      ((A.2.contextRestrict inside).evaluate K).obj
    rw [NaturalModel.interpretationPullback_evaluate, NaturalModel.contextRestrict_evaluate_native]
    exact contextInterpretation_native inside (A.2.evaluate K)
  exact congrArg (fun B : NaturalModel R (Selected.theory U)
    (A.1 ∘ (Selected.namesOfLE inside).onSort) =>
      (⟨A.1 ∘ (Selected.namesOfLE inside).onSort, B⟩ : NaturalModels R (Selected.theory U))) models

/-- Every original independent natural-linear map keeps exactly the selected carrier component. -/
theorem contextRestrictionFunctor_map_apply {U V : DeclarationContext P} (inside : U ≤ V)
    {A B : NaturalModels R (Selected.theory V)} (f : A ⟶ B)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName U)
    (x : Fin (A.1 ((Selected.namesOfLE inside).onSort s)) → K) :
    ((contextRestrictionFunctor inside).map f).val.app K s x =
      f.val.app K ((Selected.namesOfLE inside).onSort s) x := rfl

/-- The full original context order acts through the same quotient polynomial theory semantics. -/
def contextModels (P : PrimitivePresentation.{u})
    [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial] (R : Type u) [CommRing R] :
    (DeclarationContext P)ᵒᵖ ⥤ Cat.{u+1,u+1} :=
  (contextTheory P).op ⋙ PolynomialTheory.modelSemantics R

/-- The context-order functor acts by the complete native declaration-restriction functor. -/
theorem contextModels_map {U V : (DeclarationContext P)ᵒᵖ} (f : U ⟶ V) :
    ((contextModels P R).map f).toFunctor = contextRestrictionFunctor (leOfHom f.unop) := rfl

/-- The full coefficient/context family is a reindexing of the actual global polynomial rows. -/
def contextCoefficientFamily (P : PrimitivePresentation.{u})
    [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial] :
    CoefficientTheoryFamily CommRingCat.{u} (DeclarationContext P) :=
  polynomialRows.reindexFamily (contextTheory P).op polynomial_unit_natural polynomial_comp_natural

/-- The reindexed context fiber retains all ranks and all independent original natural models. -/
theorem contextCoefficientFamily_fiber (R : CommRingCat.{u}) (U : DeclarationContext P) :
    (contextCoefficientFamily P).fiber R U = Cat.of (NaturalModels R (Selected.theory U)) := rfl

/-- Native context restriction is exactly the theory action of the reindexed actual family. -/
theorem contextCoefficientFamily_theoryPullback (R : CommRingCat.{u})
    {U V : DeclarationContext P} (inside : U ≤ V) :
    (contextCoefficientFamily P).theoryPullback R (homOfLE inside) =
      contextRestrictionFunctor inside := rfl

/-- Context/ring interchange is the same actual cell of the global polynomial model family. -/
theorem contextCoefficientFamily_interchange {R S : CommRingCat.{u}} (b : R ⟶ S)
    {U V : DeclarationContext P} (inside : U ≤ V) :
    (contextCoefficientFamily P).interchange b (homOfLE inside) =
      polynomialCoefficientFamily.interchange b ((contextTheory P).map (homOfLE inside)) :=
  (((polynomialRows.reindex (contextTheory P).op).readInterchange
    (polynomialRows.reindex_unitNatural (contextTheory P).op polynomial_unit_natural)
    (polynomialRows.reindex_compNatural (contextTheory P).op polynomial_comp_natural) b (homOfLE inside))).trans
      (polynomialRows.readInterchange polynomial_unit_natural polynomial_comp_natural b
        ((contextTheory P).map (homOfLE inside))).symm

/-- The actual context-inclusion arrow satisfies the global coefficient-unit modification square. -/
theorem context_coefficientUnit {U V : DeclarationContext P} (inside : U ≤ V)
    (R : CommRingCat.{u}) :
    polynomialRows.UnitAt R ((contextTheory P).map (homOfLE inside)).op :=
  polynomial_unit_natural R _

/-- The same actual context-inclusion arrow satisfies the global scalar-tower modification square. -/
theorem context_coefficientComposition {U V : DeclarationContext P} (inside : U ≤ V)
    {R S E : CommRingCat.{u}} (b : R ⟶ S) (c : S ⟶ E) :
    polynomialRows.CompAt b c ((contextTheory P).map (homOfLE inside)).op :=
  polynomial_comp_natural b c _

section Chosen

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Lift SEM-C's original chosen supported theory functor, retaining every original arrow index. -/
def chosenTheory (C : D.ClosedContextFamily) : J ⥤ PolynomialTheory.{u} where
  obj i := ⟨Selected.theory (C.val i), inferInstance, inferInstance⟩
  map f := ObjectProperty.homMk ((D.restrictedTheoryFunctor C.val C.property).map f)
  map_id i := ObjectProperty.hom_ext _ ((D.restrictedTheoryFunctor C.val C.property).map_id i)
  map_comp f g := ObjectProperty.hom_ext _ ((D.restrictedTheoryFunctor C.val C.property).map_comp f g)

/-- At every original admissible context, reuse the actual global coefficient/theory family. -/
def chosenCoefficientFamily (C : D.ClosedContextFamily) : CoefficientTheoryFamily CommRingCat.{u} J :=
  polynomialRows.reindexFamily (chosenTheory D C).op polynomial_unit_natural polynomial_comp_natural

/-- The chosen-context family has precisely the entire original independent selected-model fiber. -/
theorem chosenCoefficientFamily_fiber (C : D.ClosedContextFamily) (R : CommRingCat.{u}) (i : J) :
    (chosenCoefficientFamily D C).fiber R i =
      Cat.of (NaturalModels R (Selected.theory (C.val i))) := rfl

/-- The chosen representative acts by its original supported natural-model pullback on every model and arrow. -/
theorem chosenCoefficientFamily_theoryPullback (C : D.ClosedContextFamily) (R : CommRingCat.{u})
    {i t : J} (f : i ⟶ t) :
    (chosenCoefficientFamily D C).theoryPullback R f =
      interpretationPullbackFunctor (C.property.representative f).restrictedInterpretation := rfl

/-- The full native model row at one chosen admissible context and coefficient ring. -/
def chosenModels (C : D.ClosedContextFamily) (R : Type u) [CommRing R] : Jᵒᵖ ⥤ Cat.{u+1,u+1} :=
  (chosenTheory D C).op ⋙ PolynomialTheory.modelSemantics R

/-- The original chosen representative commutes with the complete sigma-rank model restriction functor. -/
theorem chosenRepresentative_context_square {C E : D.ClosedContextFamily} (inside : C ≤ E)
    {i t : J} (f : i ⟶ t) :
    interpretationPullbackFunctor (R := R) (E.property.representative f).restrictedInterpretation ⋙
        contextRestrictionFunctor (inside i) =
      contextRestrictionFunctor (inside t) ⋙
        interpretationPullbackFunctor (C.property.representative f).restrictedInterpretation := by
  have objects (A : NaturalModels R (Selected.theory (E.val t))) :
      (interpretationPullbackFunctor (E.property.representative f).restrictedInterpretation ⋙
        contextRestrictionFunctor (inside i)).obj A =
      (contextRestrictionFunctor (inside t) ⋙
        interpretationPullbackFunctor (C.property.representative f).restrictedInterpretation).obj A := by
    rw [Functor.comp_obj, contextRestrictionFunctor_obj, Functor.comp_obj,
      contextRestrictionFunctor_obj]
    change (⟨(A.1 ∘ (E.property.representative f).restrictedInterpretation.onSort) ∘
      (Selected.namesOfLE (inside i)).onSort,
      (A.2.interpretationPullback (E.property.representative f).restrictedInterpretation).contextRestrict
        (inside i)⟩ : NaturalModels R (Selected.theory (C.val i))) =
      ⟨(A.1 ∘ (Selected.namesOfLE (inside t)).onSort) ∘
        (C.property.representative f).restrictedInterpretation.onSort,
        (A.2.contextRestrict (inside t)).interpretationPullback
          (C.property.representative f).restrictedInterpretation⟩
    exact congrArg (fun B : NaturalModel R (Selected.theory (C.val i))
      ((A.1 ∘ (Selected.namesOfLE (inside t)).onSort) ∘
        (C.property.representative f).restrictedInterpretation.onSort) =>
      (⟨_, B⟩ : NaturalModels R (Selected.theory (C.val i))))
        (A.2.interpretationPullback_contextRestrict (C.property.representative f)
          (E.property.representative f) (inside i) (inside t))
  refine CategoryTheory.Functor.ext objects ?_
  intro A B h
  apply NaturalModels.hom_ext
  intro K inst alg s x
  simp only [Functor.comp_map, NaturalModels.comp_apply, NaturalModels.eqToHom_apply,
    contextRestrictionFunctor_map_apply, interpretationPullbackFunctor_map_apply]; rfl

/-- At each original theory index, all closed context families act through the existing context-order functor. -/
def contextModelsAt (i : J) (R : Type u) [CommRing R] : D.ClosedContextFamilyᵒᵖ ⥤ Cat.{u+1,u+1} :=
  (D.contextEvaluation i).op ⋙ contextModels (D.presentation i) R

/-- The closed-context action is the actual entire polynomial declaration-restriction functor. -/
theorem contextModelsAt_map (i : J) {C E : D.ClosedContextFamilyᵒᵖ} (f : C ⟶ E) :
    ((contextModelsAt D i R).map f).toFunctor = contextRestrictionFunctor ((leOfHom f.unop) i) := rfl

/-- Native context reducts are natural in every original chosen theory arrow. -/
def chosenContextRestriction {C E : D.ClosedContextFamily} (inside : C ≤ E) :
    chosenModels D E R ⟶ chosenModels D C R where
  app i := (contextRestrictionFunctor (inside i.unop)).toCatHom
  naturality {_X _Y} f := Cat.ext (chosenRepresentative_context_square D inside f.unop)

/-- Context identity uses the identity of the same actual ordinary context model functor. -/
theorem chosenContextRestriction_id (C : D.ClosedContextFamily) :
    chosenContextRestriction (R := R) D (le_refl C) = 𝟙 (chosenModels D C R) := by
  apply NatTrans.ext
  funext i
  have native := (contextModelsAt D i.unop R).map_id (op C)
  exact native

/-- Successive closed-context restrictions compose through the same actual native context functor. -/
theorem chosenContextRestriction_comp {C E F : D.ClosedContextFamily}
    (inside : E ≤ C) (smaller : F ≤ E) :
    chosenContextRestriction (R := R) D inside ≫ chosenContextRestriction D smaller =
      chosenContextRestriction D (smaller.trans inside) := by
  apply NatTrans.ext
  funext i
  have native := (contextModelsAt D i.unop R).map_comp (homOfLE inside).op (homOfLE smaller).op
  exact native.symm

/-- Fixed-ring context/theory rows reuse the actual native context functors and chosen original representatives. -/
def chosenContextRows (R : Type u) [CommRing R] : TheoryRows D.ClosedContextFamilyᵒᵖ Jᵒᵖ where
  coeff i := (contextModelsAt D i.unop R).toPseudoFunctor'
  pull C {_X _Y} f := (chosenModels D C.unop R).map f
  pull_id C i := (chosenModels D C.unop R).map_id i
  pull_comp C {_X _Y _Z} f g := (chosenModels D C.unop R).map_comp f g
  square {_C _E} e {_X _Y} f := (chosenContextRestriction (R := R) D (leOfHom e.unop)).naturality f

/-- Actual context units satisfy the row-assembler's modification condition. -/
theorem chosen_context_unit_natural (R : Type u) [CommRing R] (C : D.ClosedContextFamilyᵒᵖ) :
    (chosenContextRows D R).UnitNatural C := by
  apply (chosenContextRows D R).unitOfTransport C
  intro i
  exact ⟨(contextModelsAt D i.unop R).map_id C, rfl⟩

/-- Actual context compositors satisfy the same row-assembler's modification condition. -/
theorem chosen_context_comp_natural (R : Type u) [CommRing R]
    {C E F : D.ClosedContextFamilyᵒᵖ} (f : C ⟶ E) (g : E ⟶ F) :
    (chosenContextRows D R).CompNatural f g := by
  apply (chosenContextRows D R).compOfTransport f g
  intro i
  exact ⟨(contextModelsAt D i.unop R).map_comp f g, rfl⟩

/-- The actual admissible context/theory family includes all unit, composition and interchange coherence. -/
def chosenContextFamily (R : Type u) [CommRing R] : CoefficientTheoryFamily D.ClosedContextFamilyᵒᵖ J :=
  (chosenContextRows D R).assemble (chosen_context_unit_natural D R) (chosen_context_comp_natural D R)

/-- The assembled context action is precisely the complete native polynomial reduct. -/
theorem chosenContextFamily_change {C E : D.ClosedContextFamily} (inside : C ≤ E) (i : J) :
    (chosenContextFamily D R).coefficientChange (homOfLE inside).op i =
      contextRestrictionFunctor (inside i) := rfl

/-- The exact generic replacement-term test governs the actual unrestricted family on bounded objects. -/
theorem chosenCoefficientFamily_degree_iff (C : D.ClosedContextFamily) (R : CommRingCat.{u})
    {i t : J} (f : i ⟶ t) (A : NaturalModels R (Selected.theory (C.val t)))
    (d : PrimitiveDegreeBounds (Selected.signature (C.val i))) :
    (((chosenCoefficientFamily D C).theoryPullback R f).obj A).2.val.HasDegreeBounds d ↔
      TranslationDegreeAt (C.property.representative f).restrictedInterpretation A.2 d := by
  rw [chosenCoefficientFamily_theoryPullback]
  change (A.2.interpretationPullback (C.property.representative f).restrictedInterpretation).val.HasDegreeBounds d ↔ _
  exact NaturalModel.interpretationPullback_hasDegreeBounds_iff
    (R := R) (S := Selected.theory (C.val i)) (T := Selected.theory (C.val t)) (rank := A.1)
    (C.property.representative f).restrictedInterpretation A.2 d

end Chosen

end SHIGURE.PolynomialRealizations.ContextFamilies
