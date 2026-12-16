import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportPartial
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportPrimitive
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportTest

/-! # Reading all fields, including formulas on the unchanged carrier family -/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields SheafDecl SheafBridge

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {B : Scheme.{u}}

variable (h : U ≤ V) (A : LocalData B V)

/-- Record all fields over one fixed family so that even evaluations on
individual sections can be compared without transporting the carriers. -/
private structure Fields (C : SortName U → ZariskiSheaf B) where
  /-- Operations. -/
  op : ∀ f, sheafTuple C ((signature U).totalArity f).inputs ⟶ C ((signature U).totalArity f).output
  /-- Predicates. -/
  rel : ∀ r, SheafPredicate (sheafTuple C ((signature U).relInputs r))
  /-- Domains paired with values. -/
  part : ∀ p, PartialValue (sheafTuple C ((signature U).partialArity p).inputs)
    (C ((signature U).partialArity p).output)
  /-- Quantities. -/
  qty : ∀ q, sheafTuple C ((signature U).quantityArity q).inputs ⟶ C ((signature U).quantityArity q).output

/-- Read the fields of a Chapter 4 structure. -/
private def read (X : Whole B U) : Fields (U := U) (B := B) X.carrier :=
  ⟨X.total, X.relation, fun p => ⟨X.partialDomain p, X.partialValue p⟩, X.quantity⟩

/-- Evaluate the fields on the given carriers. -/
private def Fields.whole {C : SortName U → ZariskiSheaf B} (D : Fields C) : Whole B U :=
  ⟨C, D.op, D.rel, fun p => (D.part p).domain, fun p => (D.part p).value, D.qty⟩

/-- Simultaneous comparison with the named reduct. -/
private theorem read_eq :
    read (restrictDeclarations (inclusion h) (realize A)) =
      read (realize ((res (rules B P) h).obj A)) := by
  let X := restrictDeclarations (inclusion h) (realize A)
  let Y := realize ((res (rules B P) h).obj A)
  have hp : (read X).part = (read Y).part := funext (restrict_partial h A)
  change Fields.mk X.total X.relation (read X).part X.quantity =
    Fields.mk Y.total Y.relation (read Y).part Y.quantity
  exact congrArg₂ (fun f r => Fields.mk f r (read X).part X.quantity)
    (funext (restrict_total h A)) (funext (restrict_relation h A)) |>.trans
      (congrArg₂ (fun p q => Fields.mk Y.total Y.relation p q) hp
        (funext (restrict_quantity h A)))

/-- The Chapter 4 reduct agrees with restriction in the declaration presentation. -/
theorem restrict_eq :
    restrictDeclarations (inclusion h) (realize A) =
      realize ((res (rules B P) h).obj A) :=
  congrArg Fields.whole (read_eq h A)

/-- Positive evaluation on every test, including local witnesses in an existential. -/
theorem formula_iff {Γ : List (SortName U)} (p : Formula (signature U) Γ) (T : (Over B)ᵒᵖ)
    (x : (sheafTuple (slots (cut h A.carrier)) Γ).val.obj T) :
    x ∈ ((realize ((res (rules B P) h).obj A)).interpretFormula p).carrier.obj T ↔
      (renameTuple (includeSort h) (slots A.carrier) Γ).val.app T x ∈
        ((realize A).interpretFormula ((inclusion h).formula p)).carrier.obj T := by
  have e := congrArg (fun D : Fields (slots (cut h A.carrier)) =>
    x ∈ (D.whole.interpretFormula p).carrier.obj T) (read_eq h A)
  exact (iff_of_eq e.symm).trans (restrictDeclarations_formula_iff (inclusion h) (realize A) p T x)

/-- Satisfaction on the support is equivalent to satisfaction of the written
Law translated into the larger context. -/
theorem holdsLaw_iff (l : Law (signature U)) :
    (realize ((res (rules B P) h).obj A)).holdsLaw l ↔
      (realize A).holdsLaw ((inclusion h).law l) := by
  rw [← restrict_eq, restrictDeclarations_holdsLaw_iff]

/-- An equality over a fixed carrier induces the identity on each sort. -/
private theorem Fields.onSort {C : SortName U → ZariskiSheaf B} {D E : Fields C}
    (e : D = E) (s : SortName U) :
    (eqToHom (congrArg Fields.whole e)).onSort s = 𝟙 (C s) := by
  subst E
  rfl

/-- The canonical comparison of the two restrictions fixes every retained sort. -/
theorem restrict_onSort (s : SortName U) :
    (eqToHom (restrict_eq h A)).onSort s = 𝟙 (slots (cut h A.carrier) s) :=
  Fields.onSort (read_eq h A) s

/-- The identifications are natural for arbitrary sheaf structure maps. -/
def restrictionIso (B : Scheme.{u}) :
    interpretation B V ⋙ restrictDeclarationsFunctor B (inclusion h) ≅
      res (rules B P) h ⋙ interpretation B U :=
  NatIso.ofComponents (fun X => eqToIso (restrict_eq h X)) (by
    intro X Y m
    apply SheafStructure.Hom.ext
    funext s
    change m.app s.val (h s.property) ≫ (eqToHom (restrict_eq h Y)).onSort s =
      (eqToHom (restrict_eq h X)).onSort s ≫ m.app s.val (h s.property)
    rw [restrict_onSort, restrict_onSort, Category.comp_id]
    exact (Category.id_comp (m.app s.val (h s.property))).symm)

end SHIGURE.SheafSupport
