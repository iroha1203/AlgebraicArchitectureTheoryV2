import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeTuple

/-! # Recover the structure of Chapter 4 on all retained names -/

noncomputable section
namespace SHIGURE.SheafBridge
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields SheafDecl

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {B : Scheme.{u}}

/-- A symbol is available in its own closed context. -/
theorem retained (d : Declaration P) : d ∈ (scope d).declarations :=
  DeclarationContext.subset_closure _ (Set.mem_singleton _)

/-- The declaration presentation on a fixed scheme. -/
abbrev LocalData (B : Scheme.{u}) (U : DeclarationContext P) := DeclFields.Model (rules B P) U

/-- The Chapter 4 presentation in the selected signature. -/
abbrev Whole (B : Scheme.{u}) (U : DeclarationContext P) :=
  SheafStructure (signature U) (Scheme.zariskiTopology.over B)

variable (A : LocalData B U)

/-- Read the specified domain and value on the retyped inputs. -/
def fullPartial (p : Partial U) :
    PartialValue (sheafTuple (slots A.carrier) ((signature U).partialArity p).inputs)
      (slots A.carrier ((signature U).partialArity p).output) :=
  movePartial (atInputs (includeSort (inside p.property)) (slots A.carrier)
    (congrArg Arity.inputs ((inclusion (inside p.property)).partialArity ⟨p.val, retained _⟩)))
    (Iso.refl _) (A.value _ p.property)

/-- Read every primitive on the full selected signature. -/
def realize : Whole B U where
  carrier := slots A.carrier
  total f := (atInputs (includeSort (inside f.property)) (slots A.carrier)
    (congrArg Arity.inputs ((inclusion (inside f.property)).totalArity ⟨f.val, retained _⟩))).inv ≫
      A.value _ f.property
  relation r := SheafPredicate.preimage (A.value _ r.property)
    (atInputs (includeSort (inside r.property)) (slots A.carrier)
      ((inclusion (inside r.property)).relInputs ⟨r.val, retained _⟩)).inv
  partialDomain p := (fullPartial A p).domain
  partialValue p := (fullPartial A p).value
  quantity q := (atInputs (includeSort (inside q.property)) (slots A.carrier)
    (congrArg Arity.inputs ((inclusion (inside q.property)).quantityArity ⟨q.val, retained _⟩))).inv ≫
      A.value _ q.property

end SHIGURE.SheafBridge
