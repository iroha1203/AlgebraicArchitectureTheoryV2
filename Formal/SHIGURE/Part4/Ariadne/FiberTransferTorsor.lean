import Formal.SHIGURE.Part4.Ariadne.FiberTransferClasses
import Formal.SHIGURE.Part4.Ariadne.FiberClassesTorsor

/-! # The cone action on the actual endpoint fiber -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory ConstrainedChanges
universe u
variable {C D : CochainComplex Ab.{u} ℕ} {δ : C.X 2} {F : C ⟶ D}
  {A B : Type*} [Category* A] [Category* B] {P : A ⥤ B}

/-- Transport the point set of a torsor while retaining its group. -/
private def pullTorsor {G : Type u} [AddGroup G] {P : Type*} {Q : Type*}
    (e : P ≃ Q) (d : AddTorsor G Q) : AddTorsor G P where
  nonempty := d.nonempty.map e.symm
  vadd k x := e.symm (d.vadd k (e x))
  vsub x y := d.vsub (e x) (e y)
  zero_vadd x := (congrArg e.symm (d.zero_vadd (e x))).trans (e.symm_apply_apply x)
  add_vadd k l x := by
    change e.symm (d.vadd (k + l) (e x)) = e.symm (d.vadd k (e (e.symm (d.vadd l (e x)))))
    rw [e.apply_symm_apply]
    exact congrArg e.symm (d.add_vadd k l (e x))
  vsub_vadd' x y := by
    change e.symm (d.vadd (d.vsub (e x) (e y)) (e y)) = x
    exact (congrArg e.symm (d.vsub_vadd' (e x) (e y))).trans (e.symm_apply_apply x)
  vadd_vsub' k x := by
    change d.vsub (e (e.symm (d.vadd k (e x)))) (e x) = k
    rw [e.apply_symm_apply]
    exact d.vadd_vsub' k (e x)

variable (R : Reading P F δ) (k : B) (h : Nonempty (EndpointFiber P k))

/-- The actual components form a torsor under degree zero cohomology. -/
def Reading.torsor :
    AddTorsor ((Cone.complex F).homology 0) (Quotient (isIsomorphicSetoid (EndpointFiber P k))) :=
  pullTorsor (R.classes k) (Recovery.torsor F (R.target.obj k) (h.map (R.transfer k).obj))

/-- Under the identification the action is addition of cone cocycles. -/
theorem Reading.action (x : EndpointFiber P k) (z : Cocycles (Cone.complex F) 0) :
    R.classes k ((R.torsor k h).vadd (project (Cone.complex F) 0 z) (Quotient.mk _ x)) =
      component F (R.target.obj k) (addCycle F (R.target.obj k) ((R.transfer k).obj x) z) :=
  ((R.classes k).apply_symm_apply _).trans (shift_component F _ _ z)

end SHIGURE.Ariadne.Recovery
