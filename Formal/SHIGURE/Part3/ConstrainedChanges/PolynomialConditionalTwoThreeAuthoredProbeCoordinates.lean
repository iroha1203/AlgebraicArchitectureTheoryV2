import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRectangularProbeCoordinates
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeOriginalEndpointProbes
import Formal.SHIGURE.Part2.Marked.TwoThreeLocalBasis

/-! # The same authored polynomial in the actual D(2) and D(3) matrix coordinates -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- Frame each pulled state line by the rank-one unit module for the two matrix evaluations of
Corollary 8.9. -/
private def memberFrame (i : Fin 2) :
    Marked.freeModuleSheaf (localCover.X i) 1 ≅ (localUnframed i).str.carrier SortName.state :=
  Marked.Examples.twoThreeRankOneFreeIso (localCover.X i) ≪≫ (unitModulePullbackIso (localCover.f i)).symm

/-- Substitute the two actual arrays of the original signed member
identification into its authored forward-plus-inverse coordinate polynomial. -/
def twoThreeAuthoredMatrixProbeValue (i : Fin 2) : Γ(localCover.X i, ⊤) :=
  let frame := memberFrame i
  let alpha := (originalFixedEndpoint i).onSort SortName.state
  MvPolynomial.aeval (endpointProbeChartCoordinates frame frame alpha)
    (authoredEndpointChartPolynomial frame frame
      (fun _ : Unit => twoThreeOriginalMemberStateProbe i)
      (fun _ : Unit => twoThreeOriginalMemberStateProbe i)
      (Int.castRingHom (Γ(localCover.X i, ⊤))) twoThreeEndpointProbePolynomial Sum.inl Sum.inr)

/-- Use the same state frame in both directions to recover the original member probe from the chart
polynomial of Corollary 8.9. -/
private theorem twoThreeAuthoredMatrixProbeValue_eq_member (i : Fin 2) :
    twoThreeAuthoredMatrixProbeValue i = twoThreeOriginalMemberProbeValue i :=
  authoredEndpointChartPolynomial_aeval_originalEntries (memberFrame i) (memberFrame i)
    ((originalFixedEndpoint i).onSort SortName.state)
    (fun _ : Unit => twoThreeOriginalMemberStateProbe i)
    (fun _ : Unit => twoThreeOriginalMemberStateProbe i)
    (Int.castRingHom (Γ(localCover.X i, ⊤))) twoThreeEndpointProbePolynomial

/-- The generated coordinate polynomial returns the original signed values
on the actual two members of the cover. -/
theorem twoThreeAuthoredMatrixProbe_values :
    twoThreeAuthoredMatrixProbeValue 0 = 1 + 1 ∧ twoThreeAuthoredMatrixProbeValue 1 = -1 + -1 :=
  ⟨(twoThreeAuthoredMatrixProbeValue_eq_member 0).trans twoThreeOriginalMemberProbe_values.1,
    (twoThreeAuthoredMatrixProbeValue_eq_member 1).trans twoThreeOriginalMemberProbe_values.2⟩

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
