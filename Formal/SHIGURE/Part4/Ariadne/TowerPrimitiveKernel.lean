import Formal.SHIGURE.Part4.Ariadne.TowerPrimitiveProjection

/-! # Restriction to the kernel in Construction 11.20 -/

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

omit [Quiver V] in
/-- The comparison takes every vertical automorphism to one above
the identity, by the first commuting square. -/
theorem mem_vertical (a : Vertical p (X x)) :
    T.upper.mapAut _ a.val ∈ Vertical p' (T.upper.obj (X x)) := by
  apply MonoidHom.mem_ker.mpr
  apply Aut.ext
  change (T.upper ⋙ p').map (arrow a) = 𝟙 _
  rw [Functor.congr_hom T.first]
  simp [map_arrow]

/-- Restrict the actual functor and transport along the chosen equality
of target objects. -/
def vertical (x : V) : Vertical p (X x) →* Vertical p' (Y x) :=
  (Conjugate.vertical p' (eqToIso (T.obj x))).toMonoidHom.comp
    (((T.upper.mapAut _).comp (Vertical p (X x)).subtype).codRestrict _
      fun a => mem_vertical T a)

omit [Quiver V] in
/-- The transported automorphism has exactly the image arrow. -/
theorem arrow_vertical (a : Vertical p (X x)) :
    arrow (vertical T x a) = send T (arrow a) := rfl

/-- The map on additive coordinates is induced by the restricted functor. -/
def phi (R : Selection p q X) (R' : Selection p' q' Y) (x : V) :
    R.A x →+ R'.A x where
  toFun a := (R'.coordinates x).symm (Additive.ofMul (vertical T x (R.vertical a)))
  map_zero' := congrArg (fun v => (R'.coordinates x).symm (Additive.ofMul v))
    (map_one (vertical T x))
  map_add' a b := congrArg (fun v => (R'.coordinates x).symm (Additive.ofMul v))
    (map_mul (vertical T x) (R.vertical a) (R.vertical b))

/-- The actual inclusion of a vertex correction commutes with transport. -/
theorem send_act (a : R.A x) :
    send T (R.act a) = R'.act (phi T R R' x a) := rfl

end SHIGURE.Ariadne.TowerMap
