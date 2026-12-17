import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionTests
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaOrbitFree
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaDescentIso

/-! # The generated comparison and actual states on the intersection diagram -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite Cech
universe i u w t r s a b
variable {I : Type i} [LinearOrder I] {X : Type u} {U : I → Set X}
variable {P : Presentation.{u,u,w} (Region U)} {E : Equations.{u,u,w,t,r,s} (Region U)}
variable {L : Reading P E} {D : Actions.{u,u,w,t,r,s,a,b} L}

namespace LocalData
variable (B : LocalData D)
attribute [local instance] Actions.words Actions.quotientAction Actions.shifts

/-- Theorem 12.6. The comparison is generated on the entire intersection diagram. -/
def phi : P.semantic ≅ E.coeff :=
  L.coefficientIso B.killed B.contained B.onto

/-- The isomorphism reads actual residuals on the class of any generator. -/
theorem phi_generator (A : (Region U)ᵒᵖ) (d : P.S.obj A) :
    B.phi.hom.app A (P.project A (FreeAbelianGroup.of d)) =
      E.residual A (L.read A d) (L.index A d) (L.support A d) :=
  (L.coefficientIso_hom_project B.killed B.contained B.onto A _).trans (L.extend_of A d)

/-- Use the equation ring as the explicit type of the image in the action. -/
abbrev image (A : (Region U)ᵒᵖ) (q : P.Group A) : E.Ring A := B.phi.hom.app A q

/-- The original β is equivariant for the generated comparison and the quotient action. -/
theorem equivariant (A : (Region U)ᵒᵖ) (q : P.Group A) (x : D.X.obj A) :
    D.β A (q +ᵥ x) = B.image A q +ᵥ D.β A x := by
  obtain ⟨g,rfl⟩ := P.project_onto A q
  rw [D.project_vadd,D.equivariant]
  rfl

end LocalData

end SHIGURE.Saga
