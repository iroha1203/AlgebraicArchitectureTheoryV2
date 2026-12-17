import Formal.SHIGURE.Part4.Ariadne.TowerPrimitiveKernel

/-! # The identity comparison at every tower -/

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

/-- Preserve the original object family without any change of coordinates. -/
def identity (p : E ⥤ B) (q : B ⥤ D) (X : V → E) : Triple p q p q X X where
  upper := 𝟭 _
  middle := 𝟭 _
  lower := 𝟭 _
  first := rfl
  second := rfl
  obj _ := rfl

omit [Quiver V] in
/-- Identity comparison on actual arrows. -/
theorem send_identity (f : X x ⟶ X y) : send (identity p q X) f = f := by
  simp [send, identity]

/-- All primitive data of every frame are preserved by the identity. -/
theorem preserves_identity (H : Frame K R) : Preserves (identity p q X) H H where
  original _ := send_identity _
  lift _ := send_identity _
  compare _ := send_identity _

/-- The induced endomorphism of the additive kernel acts identically. -/
theorem phi_identity (a : R.A x) : phi (identity p q X) R R x a = a := by
  apply R.act_injective
  rw [← send_act, send_identity]

end SHIGURE.Ariadne.TowerMap
