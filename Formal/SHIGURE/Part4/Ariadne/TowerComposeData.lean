import Formal.SHIGURE.Part4.Ariadne.TowerPrimitiveIdentity

/-! # Composition of the three primitive functors in Construction 11.20 -/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n' w'' t'' i'' j'' m'' n''
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y z : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}
  {E'' : Type w''} [Category.{t''} E''] {B'' : Type i''} [Category.{j''} B'']
  {D'' : Type m''} [Category.{n''} D''] {p'' : E'' ⥤ B''} {q'' : B'' ⥤ D''}
  {Z : V → E''} {R'' : Selection p'' q'' Z} {H'' : Frame K R''}
  {T : Triple p q p' q' X Y} {U : Triple p' q' p'' q'' Y Z}

/-- Compose at each level, transporting the first object equality
by the second upper functor. -/
def comp (T : Triple p q p' q' X Y) (U : Triple p' q' p'' q'' Y Z) :
    Triple p q p'' q'' X Z where
  upper := T.upper ⋙ U.upper
  middle := T.middle ⋙ U.middle
  lower := T.lower ⋙ U.lower
  first := by rw [Functor.assoc, U.first, ← Functor.assoc, T.first, Functor.assoc]
  second := by rw [Functor.assoc, U.second, ← Functor.assoc, T.second, Functor.assoc]
  obj x := (congrArg U.upper.obj (T.obj x)).trans (U.obj x)

omit [Quiver V] in
/-- Transporting the actual arrow in two stages gives the composite. -/
theorem send_compose (T : Triple p q p' q' X Y) (U : Triple p' q' p'' q'' Y Z)
    (f : X x ⟶ X y) : send (comp T U) f = send U (send T f) := by
  simp only [send, comp, Functor.comp_map, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Preservation of all the primitive choices is closed under composition. -/
theorem Preserves.comp (h : Preserves T H H') (k : Preserves U H' H'') :
    Preserves (TowerMap.comp T U) H H'' where
  original e := by rw [send_compose, h.original, k.original]
  lift e := by rw [send_compose, h.lift, k.lift]
  compare f := by rw [send_compose, h.compare, k.compare]

/-- The kernel homomorphisms compose at each vertex. -/
theorem phi_comp (T : Triple p q p' q' X Y) (U : Triple p' q' p'' q'' Y Z)
    (R' : Selection p' q' Y) (R'' : Selection p'' q'' Z) (a : R.A x) :
    phi (comp T U) R R'' x a = phi U R' R'' x (phi T R R' x a) := by
  apply R''.act_injective
  rw [← send_act, ← send_act, ← send_act, send_compose]

end SHIGURE.Ariadne.TowerMap
