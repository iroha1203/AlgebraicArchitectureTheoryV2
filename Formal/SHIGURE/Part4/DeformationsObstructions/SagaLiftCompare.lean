import Formal.SHIGURE.Part4.DeformationsObstructions.SagaLiftMarked

/-! # The comparison formula for the two specified cocycles of Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite Cech
universe i u w t r s a b
variable {I : Type i} [LinearOrder I] {X : Type u} {U : I → Set X}
variable {P : Presentation.{u,u,w} (Region U)} {E : Equations.{u,u,w,t,r,s} (Region U)}
variable {L : Reading P E} {D : Actions.{u,u,w,t,r,s,a,b} L}

namespace LocalData
variable (B : LocalData D)

/-- The original comparison commutes with each of the two restrictions. -/
theorem compare_end (z : Simplex I 1) (k : Fin 2) :
    B.equationLifts.endValue B.applied z k =
      D.β (op (overlap U z)) (B.semanticLifts.endValue B.states z k) :=
  D.natural (homOfLE (face_le U z k)).op _

/-- Equivariance transports actual differences between states. -/
theorem compare_sub (A : Region U) (x y : B.semanticLifts.fiber A) :
    letI := B.semanticLifts.torsor
    letI := B.equationLifts.torsor
    (show B.equationLifts.fiber A from D.β (op A) x) -ᵥ
      (show B.equationLifts.fiber A from D.β (op A) y) =
      B.phi.hom.app (op A) (x -ᵥ y) := by
  letI := B.semanticLifts.torsor
  letI := B.equationLifts.torsor
  apply (eq_vadd_iff_vsub_eq _ _ _).mp
  exact (congrArg (D.β (op A)) (vsub_vadd x y).symm).trans (B.equivariant _ _ _)

/-- The image choices give the image cocycle even before taking classes. -/
theorem compare_difference :
    B.equationLifts.difference B.applied =
      act B.phi.hom 1 (B.semanticLifts.difference B.states) := by
  funext z
  unfold Lifts.difference
  rw [compare_end,compare_end]
  exact B.compare_sub _ _ _

/-- The correction for the independently specified lifts has the positive sign. -/
theorem formula :
    B.equationLifts.difference B.equations =
      act B.phi.hom 1 (B.semanticLifts.difference B.states) + delta E.coeff 0 B.correction := by
  rw [← B.correct,B.equationLifts.difference_translate,B.compare_difference]

end LocalData

end SHIGURE.Saga
