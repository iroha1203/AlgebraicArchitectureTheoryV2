import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeInputs
import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclRules
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeStructure
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverComparison

/-! # Reading polynomial coefficient models in declaration scopes

## Implementation notes

Use the actual coefficient category with the empty equation family for
primitives. Supported equations are tested on its reducts, so they do not
introduce any new choices of witnesses in the objects or their arrows.
-/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl
open SheafBridge (includeSort inclusion)

universe u
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)

/-- Retaining names in a total signature never introduces a relation. -/
instance noRelations (U : DeclarationContext P) : IsEmpty (signature U).Rel :=
  ⟨fun v => isEmptyElim v.val⟩

/-- The same restriction has no partial operations. -/
instance noPartial (U : DeclarationContext P) : IsEmpty (signature U).Partial :=
  ⟨fun v => isEmptyElim v.val⟩

/-- Retain the original bounds on both sorts of symbols. -/
def bounds (U : DeclarationContext P) : SheafPolynomialDegreeBounds (signature U) :=
  ⟨fun f => b.total f.val, fun q => b.quantity q.val⟩

/-- Primitive operations before imposing supported Laws. -/
abbrev theory (U : DeclarationContext P) :=
  equationTheory (fun i : PEmpty.{u+1} => (i.elim : ActualPolynomialEquation (signature U)))

/-- The source category of the polynomial coefficient comparison. -/
abbrev Whole (S : Scheme.{u}) (U : DeclarationContext P) :=
  SheafPolynomialModel S (theory U) (fun s => r s.val) (bounds b U)

/-- The source category of the polynomial declaration comparison. -/
abbrev LocalData (S : Scheme.{u}) (U : DeclarationContext P) :=
  DeclFields.Model (rules S P r b) U

/-- Relabel the input of one bounded operation. -/
def readValue {I J O : S.Modules} {n : ℕ} (e : I ≅ J)
    (hI : IsFiniteLocallyFreeModule I) (hJ : IsFiniteLocallyFreeModule J)
    (hO : IsFiniteLocallyFreeModule O) (a : Bounded J O n) : Bounded I O n :=
  ⟨(SheafNaturalMap.ofModuleHom e.hom).comp a.val, a.property.precomp e.hom hJ hI hO n⟩

variable {r b} (A : Whole r b S U)

/-- The underlying bundle with its original finite local freeness. -/
abbrev bundle (s : SortName U) : Bundle S :=
  ⟨A.str.carrier s, (A.carrierRank s).1⟩

/-- Compare the declared total profile with its profile among all retained names. -/
def totalIso (f : Total U) :=
  atInputs (includeSort (inside f.property)) A.str.carrier
    (congrArg Arity.inputs ((inclusion (inside f.property)).totalArity
      ⟨f.val, SheafBridge.retained _⟩))

/-- The input comparison for a quantity, including nullary quantities. -/
def quantityIso (q : Quantity U) :=
  atInputs (includeSort (inside q.property)) A.str.carrier
    (congrArg Arity.inputs ((inclusion (inside q.property)).quantityArity
      ⟨q.val, SheafBridge.retained _⟩))

/-- Keep every prescribed rank and every operation with its original degree bound. -/
def decompose : LocalData r b S U where
  carrier s h := bundle A ⟨s, h⟩
  value d h := by
    cases d with
    | sort s => exact ⟨A.carrierRank ⟨s, h⟩⟩
    | total f =>
      exact readValue (totalIso A ⟨f, h⟩)
        (inputs_finiteLocallyFree _ (fun s => bundle A (includeSort (inside h) s)))
        (polynomialInputModule_finiteLocallyFree A.str.carrier _ (fun s => (A.carrierRank s).1))
        (A.carrierRank ((signature U).totalArity ⟨f, h⟩).output).1 ⟨A.str.total ⟨f, h⟩, A.bounded.1 ⟨f, h⟩⟩
    | quantity q =>
      exact readValue (quantityIso A ⟨q, h⟩)
        (inputs_finiteLocallyFree _ (fun s => bundle A (includeSort (inside h) s)))
        (polynomialInputModule_finiteLocallyFree A.str.carrier _ (fun s => (A.carrierRank s).1))
        (A.carrierRank ((signature U).quantityArity ⟨q, h⟩).output).1 ⟨A.str.quantity ⟨q, h⟩, A.bounded.2 ⟨q, h⟩⟩
    | relation v => exact False.elim (IsEmpty.false v)
    | partialOp v => exact False.elim (IsEmpty.false v)
    | law _ => exact PUnit.unit

end SHIGURE.PolyBridge
