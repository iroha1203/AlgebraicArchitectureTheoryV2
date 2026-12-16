import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeRead

/-!
# Assembling the selected tensor signature of Setting 10.1

## Implementation notes

Each total operation or quantity consumes the ordered tensor of its inputs.
Each inclusion lands in that tensor. The two constructions therefore use
opposite directions of the same positional isomorphism. The domain modules
and the partial values on them are unchanged.
-/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort inclusion retained)

universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} {S : Scheme.{u}}
  (A : LocalData S U)

/-- The original module at each retained sort. -/
abbrev carriers (s : SortName U) : S.Modules := (slots A.carrier s).obj

/-- Assemble the total operations and quantities on the selected signature. -/
def underlying : QuasiCoherentSchemeTensorStructure S (signature U) :=
  ⟨{ carrier := carriers A
     total := fun f => (atInputs (includeSort (inside f.property)) (carriers A)
       (congrArg Arity.inputs ((inclusion (inside f.property)).totalArity
         ⟨f.val, retained _⟩))).inv ≫ (A.value (.total f.val) f.property).down
     quantity := fun q => (atInputs (includeSort (inside q.property)) (carriers A)
       (congrArg Arity.inputs ((inclusion (inside q.property)).quantityArity
         ⟨q.val, retained _⟩))).inv ≫ (A.value (.quantity q.val) q.property).down },
    fun s => (slots A.carrier s).property⟩

/-- Retain the given quasi-coherent module of a relation or partial operation. -/
def localDomain : TensorDomains.Slot (signature U) → QC S
  | .inl r => (A.value (.relation r.val) r.property).domain
  | .inr p => (A.value (.partialOp p.val) p.property).domain

/-- Each specified domain maps into the tensor of the corresponding global inputs. -/
def embedding : ∀ d, (localDomain A d).obj ⟶
    tensorModules (carriers A) (TensorDomains.inputs (signature U) d)
  | .inl r => (A.value (.relation r.val) r.property).incl ≫
    (atInputs (includeSort (inside r.property)) (carriers A)
      ((inclusion (inside r.property)).relInputs ⟨r.val, retained _⟩)).hom
  | .inr p => (A.value (.partialOp p.val) p.property).incl ≫
    (atInputs (includeSort (inside p.property)) (carriers A)
      (congrArg Arity.inputs ((inclusion (inside p.property)).partialArity
        ⟨p.val, retained _⟩))).hom

/-- Changing the ambient tensor by an isomorphism preserves monicity. -/
theorem embedding_mono (d : TensorDomains.Slot (signature U)) : Mono (embedding A d) := by
  cases d with
  | inl r =>
    unfold embedding
    exact (mono_comp_iff_of_mono _ _).mpr (A.value (.relation r.val) r.property).mono
  | inr p =>
    unfold embedding
    exact (mono_comp_iff_of_mono _ _).mpr (A.value (.partialOp p.val) p.property).mono

/-- Form the coefficient presentation of Setting 10.1 with the original partial values. -/
def realize : Whole S U :=
  TensorDomains.ofDomains (underlying A) (fun d => (localDomain A d).obj)
    (fun d => (localDomain A d).property) (embedding A)
    (fun p => (A.value (.partialOp p.val) p.property).value) (embedding_mono A)

/-- Read the original total operation on the selected signature. -/
theorem realize_total (f : Total U) :
    (TensorDomains.original (realize A).obj).obj.total f = (underlying A).obj.total f :=
  TensorDomains.original_ofDomains_total _ _ _ _ _ _ _

/-- Read the original quantity on the selected signature. -/
theorem realize_quantity (q : Quantity U) :
    (TensorDomains.original (realize A).obj).obj.quantity q = (underlying A).obj.quantity q :=
  TensorDomains.original_ofDomains_quantity _ _ _ _ _ _ _

/-- The inclusion in the realized model is precisely the reindexed embedding. -/
theorem realize_inclusion (d : TensorDomains.Slot (signature U)) :
    TensorDomains.inclusion (realize A) d = embedding A d :=
  TensorDomains.ofDomains_inclusion _ _ _ _ _ _ _

/-- The partial value is read on the same specified domain. -/
theorem realize_value (p : Partial U) :
    TensorDomains.value (realize A).obj p = (A.value (.partialOp p.val) p.property).value :=
  TensorDomains.ofDomains_value _ _ _ _ _ _ _

end SHIGURE.TensorBridge
