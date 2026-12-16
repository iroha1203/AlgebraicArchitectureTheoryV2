import Formal.SHIGURE.Part4.Ariadne.LocalRepairData
import Formal.SHIGURE.Part4.Ariadne.SectionsExample
import Formal.SHIGURE.Part4.Ariadne.RepairExample

/-! # A local repair on the face of the two-loop example in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- Both edges and the face are present. The three-cell is omitted. -/
def facePlan (g : G) : LocalSolution (frame g) firstLoop boundary :=
  ⟨onFace g, onFace_equation g⟩

/-- Realizing the local plan on a retained edge gives the actual global operation. -/
theorem facePlan_op (g : G) (e : boundary.edges) :
    (facePlan g).realize.op e.val = (repair g).op e.val :=
  boundary.adjusted_cut (selection G) (rightOnly g) e

/-- A nonidentity comparison prevents the unadjusted operations from being a local repair. -/
theorem facePlan_required (g : G) (hg : g ≠ 1)
    (a : LocalRepair (frame g) firstLoop boundary) :
    a.op ≠ (selection G).base := by
  intro h
  have e := a.face ⟨(), trivial⟩
  rw [h] at e
  exact hg ((delta_iff g ()).mp (((frame g).delta_zero_iff ()).mpr e))

end SHIGURE.Ariadne.ReferenceExample
