import Formal.SHIGURE.Part3.SemanticChanges.OrderedSetContextModels
import Formal.SHIGURE.Part3.SemanticChanges.TheoryRowsReindex
import Formal.SHIGURE.Part1.NameOnlyComposition

/-! # Native copying reducts for closed declaration contexts

Required Laws are retained by the actual context-name interpretation. Its
copying pullback is the existing declaration reduct, on structures and arrows.
Native coefficient rows are reused along the supported theory functor.
-/

open AlgebraicGeometry CategoryTheory Opposite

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
  total := (Selected.namesOfLE inside).toInterpretation.total
  quantity := (Selected.namesOfLE inside).toInterpretation.quantity
  partialDefined := (Selected.namesOfLE inside).toInterpretation.partialDefined
  definedPartial := (Selected.namesOfLE inside).toInterpretation.definedPartial
  preserves l := by
    let n := Selected.namesOfLE inside
    have required : Derivation (Selected.theory U)
        (n.formula ((Selected.theory V).law l).input)
        (n.formula ((Selected.theory V).law l).conclusion) := by
      change Derivation (Selected.theory U) (n.law ((Selected.theory V).law l)).input
        (n.law ((Selected.theory V).law l)).conclusion
      rw [Selected.namesOfLE_requiredLaw inside l]
      exact .required (Selected.requiredNameOfLE inside l)
    exact .cut (n.formulaComparison ((Selected.theory V).law l).input).1
      (.cut required (n.formulaComparison ((Selected.theory V).law l).conclusion).2)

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
  simp only [copying_eqToHom_onSort, eqToHom_refl, Category.id_comp, Category.comp_id]

namespace ChosenInterpretations

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- Reindex the existing native copying rows at the actual selected theories and supported representatives. -/
def copyingContextRows (U : D.ClosedContextFamily) :=
  CopyingTheory.copyingRows.reindex (D.restrictedTheoryFunctor U.val U.property).op

/-- The coherent copying coefficient family inherits its native unit, composition and interchange cells. -/
def copyingContextFamily (U : D.ClosedContextFamily) :=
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

end ChosenInterpretations
end SHIGURE.SemanticChanges.SetTheory
