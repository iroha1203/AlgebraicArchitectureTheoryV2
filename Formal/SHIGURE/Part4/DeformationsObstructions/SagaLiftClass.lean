import Formal.SHIGURE.Part4.DeformationsObstructions.SagaLiftCompare
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffClass
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftGlobal

/-! # Transport of the specified Čech class and existence in Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite Cech
universe i u w t r s a b
variable {I : Type i} [LinearOrder I] {X : Type u} {U : I → Set X}
variable {P : Presentation.{u,u,w} (Region U)} {E : Equations.{u,u,w,t,r,s} (Region U)}
variable {L : Reading P E} {D : Actions.{u,u,w,t,r,s,a,b} L}

namespace LocalData
variable (B : LocalData D)

/-- The specified semantic class goes to the specified equation class. -/
theorem specified :
    (cohomologyIso B.phi 1).hom B.semanticLifts.specified = B.equationLifts.specified := by
  rw [B.semanticLifts.compute B.states, B.equationLifts.compute B.applied]
  refine (classOf_map B.phi.hom (B.semanticLifts.marked B.states)).trans ?_
  exact congrArg (classOf E.coeff 1) (Subtype.ext B.compare_difference.symm)

/-- Either specified class tests the same obstruction. -/
theorem vanishing : B.equationLifts.specified = 0 ↔ B.semanticLifts.specified = 0 := by
  rw [← B.specified]
  constructor
  · intro h
    have h' := congrArg (cohomologyIso B.phi 1).inv h
    exact (ConcreteCategory.congr_hom (cohomologyIso B.phi 1).hom_inv_id
      B.semanticLifts.specified).symm.trans (h'.trans (map_zero _))
  · exact fun h => by rw [h,map_zero]

variable {G : Type*} (res : ∀ A : Region U, G → B.semanticLifts.fiber A)
  (nat : ∀ {A B' : Region U} (h : A ≤ B') (x : G),
    B.semanticLifts.restrict h (res B' x) = res A x)

/-- With the actual semantic matching bijection, both specified classes
detect existence of global semantic states. -/
theorem existence (strict : Function.Bijective (B.semanticLifts.matching res nat)) :
    (B.semanticLifts.specified = 0 ↔ Nonempty G) ∧
      (B.equationLifts.specified = 0 ↔ Nonempty G) := by
  have h := B.semanticLifts.specified_zero res nat strict
  exact ⟨h,B.vanishing.trans h⟩

end LocalData

end SHIGURE.Saga
