import Formal.SHIGURE.Part4.Ariadne.ChangeClassification

/-! # The transported action on shifted orbits in Theorem 11.5 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


/-- Transport the point set of a torsor while retaining its group. -/
private def pullTorsor {G : Type u} [AddGroup G] {P : Type v} {Q : Type w}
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

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (a : R.C1)
  (hne : Nonempty (Repair H L S))

/-- The torsor of shifted orbits when a repair exists. -/
def anchoredTorsor : AddTorsor (L.H1 S H) (AnchoredOrbit H L S a) :=
  pullTorsor (orbitEquiv H L S a) (Components.torsor hne)

/-- Passing to actual repairs intertwines both translations. -/
theorem orbitEquiv_vadd (k : L.H1 S H) (x : AnchoredOrbit H L S a) :
    orbitEquiv H L S a ((anchoredTorsor H L S a hne).vadd k x) =
      Components.shift k (orbitEquiv H L S a x) :=
  (orbitEquiv H L S a).apply_symm_apply _

/-- The difference class is unchanged by the reference shift. -/
theorem orbitEquiv_vsub (x y : AnchoredOrbit H L S a) :
    (anchoredTorsor H L S a hne).vsub x y =
      Components.diff (orbitEquiv H L S a x) (orbitEquiv H L S a y) := rfl

end SHIGURE.Ariadne
