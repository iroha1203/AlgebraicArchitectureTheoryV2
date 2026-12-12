import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitChartCore

/-! # Specify a finite unit family on the same original explicit chart -/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec

open MvPolynomial

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (units : Type u) [Finite units] (value : units → MvPolynomial P.Coordinate k)

/-- Supply the finite original unit declarations for the same diagram data. -/
def withUnitFamily : PolynomialDiagramSpec k :=
  { P with UnitName := units, unitFinite := inferInstance, unitValue := value }

variable {R : Type u}

/-- The additional unit declaration uses exactly the original raw arrays. -/
def RawData.withUnitFamily (x : P.RawData R) : (P.withUnitFamily units value).RawData R :=
  ⟨x.coefficients, x.matrices, x.parameters⟩

end SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry MvPolynomial
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}
    (units : Type u) [Finite units] (value : units → MvPolynomial P.Coordinate k)

/-- A new specification of units retains the same stored numerical arrays
and the same original local equations for operations, edges and relations. -/
def ExplicitChartCore.withUnitFamily (C : ExplicitChartCore P R) :
    ExplicitChartCore (P.withUnitFamily units value) R where
  data := PolynomialDiagramSpec.RawData.withUnitFamily P units value C.data
  law := C.law
  total := C.total
  quantity := C.quantity
  shared := C.shared
  relation := C.relation

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
