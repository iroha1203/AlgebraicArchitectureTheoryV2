import Formal.SHIGURE.Part6.RepairObservation.Conservation.Frozen
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Defect
import Formal.SHIGURE.Part4.Ariadne.FreezeFieldImages

/-! # The native decision projection for Theorem 21.17

## Implementation notes

The same ambient face module is used at every scope. Its full image
is the domain of the queries, and its smaller image is taken inside
that domain. Membership and the signed repair equation both refer to
the differential of the original scoped complex.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open CategoryTheory Quiver Freeze
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (S : Set L.Candidate)
variable (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- The residual defect space for the full promised domain. -/
abbrev Obstruction :=
  residual (permission L (R := R) S k) (edgeD L k lin Set.univ)

/-- The projection q_S on the full image of the degree-one differential. -/
def decision : (edgeD L k lin Set.univ).range →ₗ[k] Obstruction L S k lin :=
  quotientTest (permission L (R := R) S k) (edgeD L k lin Set.univ)

/-- Every class arises from an admissible unknown defect. -/
theorem decision_surjective : Function.Surjective (decision L S k lin) :=
  quotientTest_onto _ _

/-- No class outside the decision image needs to be counted. -/
theorem decision_range : (decision L S k lin).range = ⊤ :=
  LinearMap.range_eq_top.mpr (decision_surjective L S k lin)

/-- The image from permitted corrections is the native image in scope S. -/
theorem permission_image :
    (permission L (R := R) S k).map (edgeD L k lin Set.univ) = (edgeD L k lin S).range := by
  rw [permission, ← LinearMap.range_comp, edgeD_comp_includeEdges]

/-- A promised defect has zero class just when it belongs to the smaller image. -/
theorem decision_zero_iff (x : (edgeD L k lin Set.univ).range) :
    decision L S k lin x = 0 ↔ x.val ∈ (edgeD L k lin S).range := by
  rw [decision, quotientTest_zero, permission_image]

/-- The promised defect has zero class just when an actual signed correction exists. -/
theorem decision_repair_iff (x : (edgeD L k lin Set.univ).range) :
    decision L S k lin x = 0 ↔ ∃ h : L.C1 R S, L.d1 R S h = -x.val := by
  rw [decision_zero_iff, ← Submodule.neg_mem_iff]
  rfl

/-- The zero defect is a soluble point of the promised input space. -/
theorem decision_zero : decision L S k lin 0 = 0 := map_zero _

end SHIGURE.Ariadne.Conservation
