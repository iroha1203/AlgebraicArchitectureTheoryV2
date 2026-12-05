import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputs
import Formal.SHIGURE.Part1.StructureMaps

/-! # Independent sheaf operations and actual model evaluation

The shared operation data and typed evaluator do not use affine coefficient
coordinates or degree bounds. Keeping them here lets test naturality depend
only on the actual module points and the original Part I evaluator.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory

/-- A locally free polynomial structure before imposing its independent Laws. -/
structure SheafPolynomialStructure (X : Scheme.{u}) (sig : Signature.{u}) where
  /-- The actual sheaf of modules at each sort. -/
  carrier : sig.SortType → X.Modules
  /-- An independently supplied total operation on all test schemes. -/
  total (f : sig.Total) :
    SheafNaturalMap (polynomialInputModule carrier (sig.totalArity f).inputs)
      (carrier (sig.totalArity f).output)
  /-- An independently supplied quantity on all test schemes. -/
  quantity (q : sig.Quantity) :
    SheafNaturalMap (polynomialInputModule carrier (sig.quantityArity q).inputs)
      (carrier (sig.quantityArity q).output)

variable {X : Scheme.{u}} {sig : Signature.{u}}

/-- The actual carrier family and both primitive families determine the whole structure. -/
@[ext] theorem SheafPolynomialStructure.ext {A B : SheafPolynomialStructure X sig}
    (carriers : A.carrier = B.carrier) (totals : HEq A.total B.total)
    (quantities : HEq A.quantity B.quantity) : A = B := by
  cases A
  cases B
  cases carriers
  cases eq_of_heq totals
  cases eq_of_heq quantities
  rfl

/-- The same degree bounds for totals and quantities, indexed by their original names. -/
structure SheafPolynomialDegreeBounds (sig : Signature.{u}) where
  /-- The total-degree bound for each total operation. -/
  total : sig.Total → ℕ
  /-- The total-degree bound for each quantity. -/
  quantity : sig.Quantity → ℕ

/-- The original name-indexed numerical bounds determine the whole degree data. -/
@[ext] theorem SheafPolynomialDegreeBounds.ext {d e : SheafPolynomialDegreeBounds sig}
    (totals : d.total = e.total) (quantities : d.quantity = e.quantity) : d = e := by
  cases d
  cases e
  cases totals
  cases quantities
  rfl

variable [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- Every original test scheme evaluates to an actual Part I structure. -/
def SheafPolynomialStructure.toStructure (A : SheafPolynomialStructure X sig)
    (Y : Scheme.{u}) (g : Y ⟶ X) : Structure sig where
  carrier s := ModulePoint (A.carrier s) g
  total f a := (A.total f).app Y g ((polynomialInputPointEquiv A.carrier _ g).symm a)
  quantity q a := (A.quantity q).app Y g ((polynomialInputPointEquiv A.carrier _ g).symm a)
  relation r := isEmptyElim r
  partialDomain p := isEmptyElim p
  partialValue p := isEmptyElim p

end SHIGURE.PolynomialRealizations
