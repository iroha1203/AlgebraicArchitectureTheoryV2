import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverVertex

/-! # Specified local states and completeness tests in Theorem 12.6

## Implementation notes

Completeness is tested only where the intersection is nonempty. For an
empty intersection we ask for trivial coefficients. The singleton state
conditions will follow from local choices and transitivity for these groups.
 -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite Cech
universe i u w t r s a b
variable {I : Type i} [LinearOrder I] {X : Type u} {U : I → Set X}
variable {P : Presentation.{u,u,w} (Region U)} {E : Equations.{u,u,w,t,r,s} (Region U)}
variable {L : Reading P E} {D : Actions.{u,u,w,t,r,s,a,b} L}

/-- Hypotheses 4–6 on the original diagram. No chosen state on intersections,
quotient comparison or cohomology class enters these tests. -/
structure LocalData (D : Actions.{u,u,w,t,r,s,a,b} L) where
  /-- The actual chosen states on the cover members. -/
  state : ∀ z : Simplex I 0, D.X.obj (op (overlap U z))
  /-- The separately chosen equation lifts on those members. -/
  lift : ∀ z : Simplex I 0, D.Y.obj (op (overlap U z))
  /-- First completeness test on nonempty regions. -/
  complete : ∀ A : Region U, A.val.Nonempty → (L.extend (op A)).ker ≤ P.rel (op A)
  /-- Second completeness test on nonempty regions. -/
  covers : ∀ A : Region U, A.val.Nonempty → Function.Surjective (L.extend (op A))
  /-- No nonzero semantic coefficient remains on the empty set. -/
  emptySem : ∀ A : Region U, A.val = ∅ → Subsingleton (P.Group (op A))
  /-- The empty equation quotient is the zero ring. -/
  emptyEq : ∀ A : Region U, A.val = ∅ → Subsingleton (E.Ring (op A))

namespace LocalData
variable (B : LocalData D)

include B in
/-- Use an actual restriction of a specified state. -/
theorem occupied (A : Region U) : Nonempty (D.X.obj (op A)) := by
  obtain ⟨z,h⟩ := exists_vertex U A
  exact ⟨D.X.map (homOfLE h).op (B.state z)⟩

include B in
/-- Equation lifts exist independently by restriction of the specified lifts. -/
theorem lifted (A : Region U) : Nonempty (D.Y.obj (op A)) := by
  obtain ⟨z,h⟩ := exists_vertex U A
  exact ⟨D.Y.map (homOfLE h).op (B.lift z)⟩

end LocalData

end SHIGURE.Saga
