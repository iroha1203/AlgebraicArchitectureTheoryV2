import Formal.SHIGURE.Part4.Ariadne.TowerPrimitiveKernel
import Formal.SHIGURE.Part4.Ariadne.AdjustmentFace

/-! # Transport and defect from primitive comparison data -/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n'
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y z : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}

variable {T : Triple p q p' q' X Y}

/-- Paths are sent to the paths with the same edge names. -/
theorem Preserves.path (h : Preserves T H H') (a : Path x y) :
    send T (R.path a) = R'.path a := by
  unfold Selection.path
  induction a with
  | nil => exact send_id T _
  | cons a e ih => rw [Operations.path_cons, send_comp, ih, h.base, Operations.path_cons]

/-- Uniqueness of the factorization in the target tower gives naturality
of transport along any path, including a single edge. -/
theorem Preserves.rho (h : Preserves T H H') (a : Path x y) (b : R.A x) :
    phi T R R' y (R.rho a b) = R'.rho a (phi T R R' x b) := by
  apply R'.rho_unique
  have e := congrArg (send T (x := x) (y := y)) (R.rho_spec a b)
  simpa only [send_comp, h.path, send_act T (R' := R')] using e

/-- Applying the comparison to (11.2) determines the target defect. -/
theorem Preserves.delta (h : Preserves T H H') (f : K.F) :
    phi T R R' _ (H.delta f) = H'.delta f := by
  apply H'.delta_unique
  have e := congrArg (send T (x := K.src f) (y := K.tgt f)) (H.delta_spec f)
  simpa only [send_comp, h.path, h.compare, send_act T (R' := R')] using e

end SHIGURE.Ariadne.TowerMap
