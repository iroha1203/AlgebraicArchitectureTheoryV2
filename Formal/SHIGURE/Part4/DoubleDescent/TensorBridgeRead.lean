import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeStructure
import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclRules
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsMaps

/-!
# Reading a scheme tensor model in each declaration scope

## Implementation notes

The input tensor is ordered and can include repeated occurrences. Reindex
along the inclusion of the generated context using the positional isomorphism
of Part II. Only the ambient tensor changes for a relation or partial
operation, so the value is still a morphism on its original domain.
-/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort inclusion retained)
open scoped ZeroObject

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {S : Scheme.{u}}

/-- The primitive declaration presentation. -/
abbrev LocalData (S : Scheme.{u}) (U : DeclarationContext P) :=
  DeclFields.Model (rules S P) U

/-- The coefficient presentation with its specified domain modules. -/
abbrev Whole (S : Scheme.{u}) (U : DeclarationContext P) :=
  TensorDomains.Model S (signature U)

variable {I J : Type u} (g : I → J) (E : J → S.Modules)

/-- Compare the ordered input tensors after identifying the two lists. -/
def atInputs {Γ : List I} {Δ : List J} (e : Γ.map g = Δ) :
    tensorModules (fun i => E (g i)) Γ ≅ tensorModules E Δ := by
  subst Δ
  exact tensorModulesReindexIso g E Γ

/-- The comparison intertwines the tensor maps of arbitrary carrier arrows. -/
theorem natural {E F : J → S.Modules} (m : ∀ j, E j ⟶ F j)
    {Γ : List I} {Δ : List J} (e : Γ.map g = Δ) :
    tensorModulesMap (fun i => m (g i)) Γ ≫ (atInputs g F e).hom =
      (atInputs g E e).hom ≫ tensorModulesMap m Δ := by
  subst Δ
  exact tensorModulesReindexIso_naturality g m Γ

variable (B : Whole S U)

/-- On a total symbol the input comparison points towards the original inputs. -/
def totalIso (f : Total U) :=
  atInputs (includeSort (inside f.property)) (TensorDomains.carrier B.obj)
    (congrArg Arity.inputs ((inclusion (inside f.property)).totalArity ⟨f.val, retained _⟩))

/-- Quantities carry the same ordered input convention as total symbols. -/
def quantityIso (q : Quantity U) :=
  atInputs (includeSort (inside q.property)) (TensorDomains.carrier B.obj)
    (congrArg Arity.inputs ((inclusion (inside q.property)).quantityArity ⟨q.val, retained _⟩))

/-- The ambient tensor of a relation. -/
def relationIso (r : Rel U) :=
  atInputs (includeSort (inside r.property)) (TensorDomains.carrier B.obj)
    ((inclusion (inside r.property)).relInputs ⟨r.val, retained _⟩)

/-- The ambient tensor of a partial operation. -/
def partialIso (p : Partial U) :=
  atInputs (includeSort (inside p.property)) (TensorDomains.carrier B.obj)
    (congrArg Arity.inputs ((inclusion (inside p.property)).partialArity ⟨p.val, retained _⟩))

/-- Forget the auxiliary ambient sort and retain the original quasi-coherent domain. -/
abbrev domain (d : TensorDomains.Slot (signature U)) : QC S :=
  ⟨TensorDomains.domain B.obj d, B.obj.property (Sum.inr (Sum.inr d))⟩

/-- Put an inclusion over the input tensor of the individual declaration. -/
def onDomain {I O : S.Modules} (d : TensorDomains.Slot (signature U))
    (e : I ≅ tensorModules (TensorDomains.carrier B.obj) (TensorDomains.inputs (signature U) d))
    (v : (domain B d).obj ⟶ O) : PartialValue I O :=
  ⟨domain B d, TensorDomains.inclusion B d ≫ e.inv,
    (mono_comp_iff_of_mono _ e.inv).mpr (TensorDomains.inclusion_mono B d), v⟩

/-- Each named field of the model, with no extension of partial maps. -/
def decompose : LocalData S U where
  carrier s h := ⟨TensorDomains.carrier B.obj ⟨s,h⟩, B.obj.property (.inl ⟨s,h⟩)⟩
  value d h := by
    cases d with
    | sort _ => exact PUnit.unit
    | law _ => exact PUnit.unit
    | total f =>
      exact ⟨(totalIso B ⟨f,h⟩).hom ≫ (TensorDomains.original B.obj).obj.total ⟨f,h⟩⟩
    | quantity q =>
      exact ⟨(quantityIso B ⟨q,h⟩).hom ≫ (TensorDomains.original B.obj).obj.quantity ⟨q,h⟩⟩
    | relation r =>
      exact onDomain B (.inl ⟨r,h⟩) (relationIso B ⟨r,h⟩) 0
    | partialOp p =>
      exact onDomain B (.inr ⟨p,h⟩) (partialIso B ⟨p,h⟩) (TensorDomains.value B.obj ⟨p,h⟩)

end SHIGURE.TensorBridge
