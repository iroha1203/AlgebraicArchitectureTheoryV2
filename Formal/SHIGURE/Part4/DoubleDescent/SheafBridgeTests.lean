import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeSquares

/-! # Testing the sheaf structure maps at their declared profiles -/

noncomputable section
namespace SHIGURE.SheafBridge
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields SheafDecl

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {B : Scheme.{u}}
variable (A C : LocalData B U) (m : Maps A.carrier C.carrier)

/-- Preservation and reflection for each total symbol in its declared arity. -/
theorem total_iff (f : Total U) :
    (rules B P (.total f.val)).Pres (X := cut (inside f.property) A.carrier)
      (Y := cut (inside f.property) C.carrier)
      (A.value _ f.property) (C.value _ f.property)
      (fun s k => m s (inside f.property k)) ↔
      (realize A).total f ≫ slotsMap m _ =
        sheafTupleMap (slotsMap m) _ ≫ (realize C).total f :=
  arrow_iff _ _ _ _
    (natural (includeSort (inside f.property)) (slotsMap m)
      (congrArg Arity.inputs ((inclusion (inside f.property)).totalArity ⟨f.val, retained _⟩)))
    (A.value _ f.property) (C.value _ f.property) (slotsMap m ((signature U).totalArity f).output)

/-- Preservation and reflection for each quantity symbol in its declared arity. -/
theorem quantity_iff (q : Quantity U) :
    (rules B P (.quantity q.val)).Pres (X := cut (inside q.property) A.carrier)
      (Y := cut (inside q.property) C.carrier)
      (A.value _ q.property) (C.value _ q.property)
      (fun s k => m s (inside q.property k)) ↔
      (realize A).quantity q ≫ slotsMap m _ =
        sheafTupleMap (slotsMap m) _ ≫ (realize C).quantity q :=
  arrow_iff _ _ _ _
    (natural (includeSort (inside q.property)) (slotsMap m)
      (congrArg Arity.inputs ((inclusion (inside q.property)).quantityArity ⟨q.val, retained _⟩)))
    (A.value _ q.property) (C.value _ q.property) (slotsMap m ((signature U).quantityArity q).output)

/-- Preservation and reflection for each relation symbol in its declared arity. -/
theorem relation_iff (r : Rel U) :
    (rules B P (.relation r.val)).Pres (X := cut (inside r.property) A.carrier)
      (Y := cut (inside r.property) C.carrier)
      (A.value _ r.property) (C.value _ r.property)
      (fun s k => m s (inside r.property k)) ↔
      ((realize A).relation r).carrier ≤
        (((realize C).relation r).preimage (sheafTupleMap (slotsMap m) _)).carrier :=
  predicate_iff _ _ _ _
    (natural (includeSort (inside r.property)) (slotsMap m)
      ((inclusion (inside r.property)).relInputs ⟨r.val, retained _⟩))
    (A.value _ r.property) (C.value _ r.property)

end SHIGURE.SheafBridge
