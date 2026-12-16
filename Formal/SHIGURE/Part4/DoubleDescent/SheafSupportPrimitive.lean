import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportTuple

/-! # Declaration restriction for total maps, quantities and predicates -/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields SheafDecl SheafBridge

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {B : Scheme.{u}}
variable (h : U ≤ V) (A : LocalData B V)

/-- Restricting a total interpretation reads precisely the specified positions. -/
theorem restrict_total (f : Total U) :
    (restrictDeclarations (inclusion h) (realize A)).total f =
      (realize ((res (rules B P) h).obj A)).total f := by
  let i := atInputs (includeSort h) (slots A.carrier) (congrArg Arity.inputs ((inclusion h).totalArity f))
  have hi : (restrictDeclarations (inclusion h) (realize A)).total f =
      i.hom ≫ (realize A).total ⟨f.val, h f.property⟩ := by
    ext T x
    change _ = ((realize A).total ⟨f.val, h f.property⟩).val.app T (i.hom.val.app T x)
    unfold i
    rw [atInputs_app]
    rfl
  rw [hi]
  have e := read_comp (includeSort (inside f.property)) (includeSort h) (slots A.carrier)
    (congrArg Arity.inputs ((inclusion (inside f.property)).totalArity ⟨f.val, SheafBridge.retained _⟩))
    (congrArg Arity.inputs ((inclusion h).totalArity f))
    (congrArg Arity.inputs ((inclusion (inside (h f.property))).totalArity ⟨f.val, SheafBridge.retained _⟩))
  exact congrArg (fun m => m ≫ A.value _ (h f.property)) e

/-- Restricting a quantity interpretation reads precisely the specified positions. -/
theorem restrict_quantity (q : Quantity U) :
    (restrictDeclarations (inclusion h) (realize A)).quantity q =
      (realize ((res (rules B P) h).obj A)).quantity q := by
  let i := atInputs (includeSort h) (slots A.carrier) (congrArg Arity.inputs ((inclusion h).quantityArity q))
  have hi : (restrictDeclarations (inclusion h) (realize A)).quantity q =
      i.hom ≫ (realize A).quantity ⟨q.val, h q.property⟩ := by
    ext T x
    change _ = ((realize A).quantity ⟨q.val, h q.property⟩).val.app T (i.hom.val.app T x)
    unfold i
    rw [atInputs_app]
    rfl
  rw [hi]
  have e := read_comp (includeSort (inside q.property)) (includeSort h) (slots A.carrier)
    (congrArg Arity.inputs ((inclusion (inside q.property)).quantityArity ⟨q.val, SheafBridge.retained _⟩))
    (congrArg Arity.inputs ((inclusion h).quantityArity q))
    (congrArg Arity.inputs ((inclusion (inside (h q.property))).quantityArity ⟨q.val, SheafBridge.retained _⟩))
  exact congrArg (fun m => m ≫ A.value _ (h q.property)) e

/-- The sections determine a subsheaf. -/
private theorem predicate_ext {X : ZariskiSheaf B} {D E : SheafPredicate X}
    (w : D.carrier = E.carrier) : D = E := by
  cases D
  cases E
  congr

/-- Restricting a relation interpretation reads precisely the specified positions. -/
theorem restrict_relation (r : Rel U) :
    (restrictDeclarations (inclusion h) (realize A)).relation r =
      (realize ((res (rules B P) h).obj A)).relation r := by
  let i := atInputs (includeSort h) (slots A.carrier) ((inclusion h).relInputs r)
  have hi : (restrictDeclarations (inclusion h) (realize A)).relation r =
      ((realize A).relation ⟨r.val, h r.property⟩).preimage i.hom := by
    apply predicate_ext
    ext T x
    change _ ↔ i.hom.val.app T x ∈ ((realize A).relation ⟨r.val, h r.property⟩).carrier.obj T
    unfold i
    rw [atInputs_app]
    exact Iff.rfl
  rw [hi]
  have e := read_comp (includeSort (inside r.property)) (includeSort h) (slots A.carrier)
    ((inclusion (inside r.property)).relInputs ⟨r.val, SheafBridge.retained _⟩)
    ((inclusion h).relInputs r)
    ((inclusion (inside (h r.property))).relInputs ⟨r.val, SheafBridge.retained _⟩)
  exact congrArg (fun m => SheafPredicate.preimage (A.value _ (h r.property)) m) e

end SHIGURE.SheafSupport
