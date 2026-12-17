import Formal.SHIGURE.Part4.Ariadne.TowerPrimitiveData

/-! # Primitive comparison of the core and the base operation -/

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

variable (T : Triple p q p' q' X Y)

section
omit [Quiver V]

/-- Sending the identity at a named object gives the identity. -/
theorem send_id (x : V) : send T (𝟙 (X x)) = 𝟙 (Y x) := by
  simp [send]

/-- Arrow transport cancels at the intermediate object. -/
theorem send_comp (f : X x ⟶ X y) (g : X y ⟶ X z) :
    send T (f ≫ g) = send T f ≫ send T g := by
  simp [send]

/-- The corresponding equality at the middle level of the tower. -/
theorem below (x : V) : T.middle.obj (p.obj (X x)) = p'.obj (Y x) :=
  (Functor.congr_obj T.first (X x)).symm.trans (congrArg p'.obj (T.obj x))

/-- The map on actual arrows lies above the specified middle functor. -/
theorem projected (f : X x ⟶ X y) :
    p'.map (send T f) = eqToHom (below T x).symm ≫
      T.middle.map (p.map f) ≫ eqToHom (below T y) := by
  rw [send, p'.map_comp, p'.map_comp, eqToHom_map, eqToHom_map]
  have h := Functor.congr_hom T.first f
  simp only [Functor.comp_map] at h
  rw [h]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

end

variable {T}

/-- The core equation follows by projecting the lift equation. -/
theorem Preserves.core (h : Preserves T H H') (e : Edge V) :
    eqToHom (below T e.2.1).symm ≫ T.middle.map (arrow (R.core e)) ≫
      eqToHom (below T e.2.1) = arrow (R'.core e) := by
  rw [← R.over, ← R'.over, projection_arrow, projection_arrow, ← projected, h.lift]

/-- The selected base is sent to the selected base. -/
theorem Preserves.base (h : Preserves T H H') (e : Edge V) :
    send T (R.base e) = R'.base e := by
  rw [Selection.base, send_comp, h.original, h.lift]
  rfl

end SHIGURE.Ariadne.TowerMap
