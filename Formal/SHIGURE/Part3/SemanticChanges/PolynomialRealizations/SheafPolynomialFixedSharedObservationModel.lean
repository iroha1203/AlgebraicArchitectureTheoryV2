import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingObservationSortContext
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedTotal

/-! # The actual shared polynomial observation carrier over the integers -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared.ObservationExample

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SemanticChanges DeclarationContext
open SchemeDescent
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory
open NativeSetTotalConsumers
open NativeSetFixedTheory.ObservationExamples (values)
open NativeCopyingTotalConsumers.ObservationFixture (Index chosen ctx point)
open NativeCopyingTotalConsumers.ObservationSortContext (selected sharedNames)
open SheafPolynomialBasicExamples (base)

instance valueRelations : IsEmpty values.Rel := inferInstanceAs (IsEmpty PEmpty)
instance valuePartials : IsEmpty values.Partial := inferInstanceAs (IsEmpty PEmpty)
instance presentationRelations (i : Index) : IsEmpty (chosen.presentation i).signature.Rel :=
  inferInstanceAs (IsEmpty PEmpty)
instance presentationPartials (i : Index) : IsEmpty (chosen.presentation i).signature.Partial :=
  inferInstanceAs (IsEmpty PEmpty)

private theorem preservesNames (U : chosen.ClosedContextFamily)
    (n : ∀ i, Subsignature values (Selected.signature (U.val i))) : PreservesNames chosen U n := by
  intro i t f
  have same : i = t := Discrete.ext (Discrete.eq_of_hom f)
  subst t
  have unit : f = 𝟙 i := Subsingleton.elim _ _
  rw [unit, (chosen.restrictedTheoryFunctor U.val U.property).map_id i, Category.comp_id]

/-- Retain the original value sort after dropping the two observation symbols. -/
def smaller : NamedContext chosen values :=
  ⟨selected, sharedNames true, @preservesNames selected (sharedNames true)⟩

private abbrev declarationInclusion : selected ≤ ctx :=
  NativeCopyingTotalConsumers.ObservationSortContext.inside

private abbrev retainedNames (i : Index) : Subsignature values (Selected.signature (ctx.val i)) :=
  retainedContextNames (declarationInclusion i) (smaller.names i)

/-- The original larger presentation still has both observations with that value sort. -/
def larger : NamedContext chosen values :=
  ⟨ctx, retainedNames, @preservesNames ctx retainedNames⟩

/-- The original proper context inclusion retains precisely the same value sort. -/
theorem inside : smaller ≤ larger := by
  change ∃ h : selected ≤ ctx, ∀ i, retainedContextNames (h i) (smaller.names i) = retainedNames i
  exact ⟨declarationInclusion, fun _ => rfl⟩

/-- The exact original degree-free theory fiber at the observation model. -/
abbrev vertexTheory := (ContextFamilies.chosenTheory chosen larger.ctx).obj point

local instance vertexRelations : IsEmpty vertexTheory.obj.signature.Rel := vertexTheory.property.1
local instance vertexPartials : IsEmpty vertexTheory.obj.signature.Partial := vertexTheory.property.2

abbrev line := unitModule base

/-- Both original unary observations are zero maps into the fixed integral line. -/
private def zeroObservationStructure : SheafPolynomialStructure base vertexTheory.obj.signature where
  carrier _ := line
  total _ := SymmetricSheafDegreeExamples.zeroNaturalMap _ _
  quantity _ := SymmetricSheafDegreeExamples.zeroNaturalMap _ _

def model : LocallyFreePolynomialModels base vertexTheory.obj :=
  ⟨fun _ => 1, zeroObservationStructure,
    (fun _ => SheafPolynomialBasicExamples.zeroStructure_rank base ActualModelExamples.SortName.state),
    fun _ _ l => nomatch l.val⟩

/-- Collapse the state in both cases, changing only the choice on the designated value. -/
def carrierChange (keepValue : Bool) : model ⟶ model where
  onSort s := if s.val && keepValue then 𝟙 line else 0
  total_comm Y g _ _ := by
    change (0 : ModulePoint line g) ≫ _ = 0
    exact zero_comp
  quantity_comm Y g _ _ := by
    change (0 : ModulePoint line g) ≫ _ = 0
    exact zero_comp

abbrev row := chosenModels chosen larger.ctx base
private abbrev nativeObject : TotalCategory row.toPseudoFunctor' :=
  ⟨point, show row.obj (op point) from model⟩

/-- The whole fixed value datum is the original named reduct of the actual model. -/
def data : SharedModels base values := (totalReduct chosen larger base).obj nativeObject

/-- The original whole model with the shared value of both observations fixed. -/
def object : FixedTotal chosen larger data := ⟨nativeObject, rfl⟩

def ambientChange (keepValue : Bool) : object.val ⟶ object.val :=
  verticalArrow row point (carrierChange keepValue)

end SHIGURE.PolynomialRealizations.FixedShared.ObservationExample
