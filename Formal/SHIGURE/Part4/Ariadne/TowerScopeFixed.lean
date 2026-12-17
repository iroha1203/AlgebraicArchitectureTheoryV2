import Formal.SHIGURE.Part4.Ariadne.TowerPathCorrection
import Formal.SHIGURE.Part4.Ariadne.TowerPathScript
import Formal.SHIGURE.Part4.Ariadne.ScopeNative

/-! # Vanishing on fixed cells in Construction 11.20 -/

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
  {K : Cells.{u,v,s,r} V}

variable (T : Triple p q p' q' X Y) (R : Selection p q X) (R' : Selection p' q' Y)
  (P : Closed K)

/-- Restrict the comparison in degree 0 to the kernel of restriction. -/
def fixed0 : P.rel0 R →+ P.rel0 R' :=
  ((map0 T R R').comp (P.rel0 R).subtype).codRestrict _ fun a => by
    change P.cut0 R' (map0 T R R' a.val) = 0
    funext x
    have h : P.cut0 R a.val = 0 := a.property
    change phi T R R' _ (P.cut0 R a.val x) = 0
    rw [h, Pi.zero_apply, map_zero]

/-- Restrict the comparison in degree 1 to the kernel of restriction. -/
def fixed1 : P.rel1 R →+ P.rel1 R' :=
  ((map1 T R R').comp (P.rel1 R).subtype).codRestrict _ fun a => by
    change P.cut1 R' (map1 T R R' a.val) = 0
    funext x
    have h : P.cut1 R a.val = 0 := a.property
    change phi T R R' _ (P.cut1 R a.val x) = 0
    rw [h, Pi.zero_apply, map_zero]

/-- Restrict the comparison in degree 2 to the kernel of restriction. -/
def fixed2 : P.rel2 R →+ P.rel2 R' :=
  ((map2 T R R' K).comp (P.rel2 R).subtype).codRestrict _ fun a => by
    change P.cut2 R' (map2 T R R' K a.val) = 0
    funext x
    have h : P.cut2 R a.val = 0 := a.property
    change phi T R R' _ (P.cut2 R a.val x) = 0
    rw [h, Pi.zero_apply, map_zero]

/-- Restrict the comparison in degree 3 to the kernel of restriction. -/
def fixed3 : P.rel3 R →+ P.rel3 R' :=
  ((map3 T R R' K).comp (P.rel3 R).subtype).codRestrict _ fun a => by
    change P.cut3 R' (map3 T R R' K a.val) = 0
    funext x
    have h : P.cut3 R a.val = 0 := a.property
    change phi T R R' _ (P.cut3 R a.val x) = 0
    rw [h, Pi.zero_apply, map_zero]

variable {T R R' P} {H : Frame K R} {H' : Frame K R'}

/-- Fixed faces are preserved by applying the comparison to their zero defects. -/
theorem Preserves.fixed (h : Preserves T H H') (e : P.Fixed H) : P.Fixed H' := by
  apply (P.fixed_iff H').mpr
  change P.cut2 R' H'.delta = 0
  rw [← h.defect]
  exact (fixed2 T R R' P (P.defect H e)).property

/-- Relative defects compare without any choice on the fixed part. -/
theorem Preserves.relative_defect (h : Preserves T H H') (e : P.Fixed H) (e' : P.Fixed H') :
    fixed2 T R R' P (P.defect H e) = P.defect H' e' := Subtype.ext h.defect

end SHIGURE.Ariadne.TowerMap
