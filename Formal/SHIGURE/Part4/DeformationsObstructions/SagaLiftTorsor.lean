import Formal.SHIGURE.Part4.DeformationsObstructions.SagaLiftIso
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftData

/-! # Both presheaves of actual lifts in Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite Cech
universe i u w t r s a b
variable {I : Type i} [LinearOrder I] {X : Type u} {U : I → Set X}
variable {P : Presentation.{u,u,w} (Region U)} {E : Equations.{u,u,w,t,r,s} (Region U)}
variable {L : Reading P E} {D : Actions.{u,u,w,t,r,s,a,b} L}

/-- Recover subtraction from the unique translation from every base point.
The underlying action remains definitionally the original one. -/
def torsorOfOrbit {G Y : Type*} [AddGroup G] [AddAction G Y] (h : Nonempty Y)
    (orb : ∀ y : Y, Function.Bijective fun g : G => g +ᵥ y) : AddTorsor G Y where
  nonempty := h
  vsub x y := (Equiv.ofBijective _ (orb y)).symm x
  vsub_vadd' x y := (Equiv.ofBijective _ (orb y)).apply_symm_apply x
  vadd_vsub' g y := (Equiv.ofBijective _ (orb y)).symm_apply_apply g

namespace LocalData
variable (B : LocalData D)
attribute [local instance] Actions.quotientAction Actions.shifts

/-- The derived semantic torsors, using the first completeness test. -/
def semanticLifts : Lifts P.semantic where
  P := D.X
  torsor A := torsorOfOrbit (G := P.Group (op A)) (B.occupied A) (D.quotient_orbit (op A) (B.contained _))
  empty := B.emptySem
  compatible h q x := D.quotient_map (homOfLE h).op q x

/-- The original equation lifts, independently of the semantic quotient. -/
def equationLifts : Lifts E.coeff where
  P := D.Y
  torsor A := torsorOfOrbit (G := E.Ring (op A)) (B.lifted A) (D.orbit (op A))
  empty := B.emptyEq
  compatible h q x := D.shift_map (homOfLE h).op q x

end LocalData

end SHIGURE.Saga
