import Formal.SHIGURE.Part4.Ariadne.IntegrateData
import Formal.SHIGURE.Part4.Ariadne.OmegaTest

/-! # Keeping and replacing local choices in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample

/-- Both inputs yield the required global conditions even if they cannot
be identified. Replacing the second by the first permits an identification. -/
theorem replace_second {G : Type*} [CommGroup G] (g h : G) (hne : g ≠ h) :
    freeLayout.P.Fixed (frame (1 : G)) ∧ (frame (1 : G)).Coherent ∧
      Gap.overlapClass (constantLoops g) (constantLoops h) ≠ 0 ∧
      Gap.overlapClass (constantLoops g) (constantLoops g) = 0 :=
  let u := Integrate.conditions (constantLoops g) (constantLoops h) doubleWhole
  ⟨u.1, u.2, (constantLoops_quotient g h hne).1, constantLoops_zero g⟩

end SHIGURE.Ariadne.ReferenceExample
