import Formal.SHIGURE.Part4.DeformationsObstructions.SagaLiftTorsor
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftTranslate
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffMap

/-! # Compare the two actual choices on members of the cover in Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite Cech
universe i u w t r s a b
variable {I : Type i} [LinearOrder I] {X : Type u} {U : I → Set X}
variable {P : Presentation.{u,u,w} (Region U)} {E : Equations.{u,u,w,t,r,s} (Region U)}
variable {L : Reading P E} {D : Actions.{u,u,w,t,r,s,a,b} L}

namespace LocalData
variable (B : LocalData D)

/-- View the specified local states as the original semantic lifts. -/
abbrev states : B.semanticLifts.Choices := B.state

/-- View the specified local equation data as lifts for the second action. -/
abbrev equations : B.equationLifts.Choices := B.lift

/-- Compare the states to their images, independently of the equation choices. -/
def applied : B.equationLifts.Choices :=
  fun z => D.β (op (overlap U z)) (B.state z)

/-- The discrepancy from the independently specified equation lifts. -/
def correction : Cochains E.coeff 0 :=
  letI := B.equationLifts.torsor
  fun z => B.equations z -ᵥ B.applied z

/-- Adding the discrepancy recovers the actual equation choices. -/
theorem correct : B.equationLifts.translate B.applied B.correction = B.equations := by
  letI := B.equationLifts.torsor
  exact funext fun z => vsub_vadd (B.equations z) (B.applied z)

/-- Each correction is forced by the two original data. -/
theorem forced (c : Cochains E.coeff 0)
    (h : B.equationLifts.translate B.applied c = B.equations) : c = B.correction := by
  letI := B.equationLifts.torsor
  funext z
  change c z = B.equations z -ᵥ B.applied z
  rw [← h]
  exact (vadd_vsub (c z) (B.applied z)).symm

end LocalData

end SHIGURE.Saga
