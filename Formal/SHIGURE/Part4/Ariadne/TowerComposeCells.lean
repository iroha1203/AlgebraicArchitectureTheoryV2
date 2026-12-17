import Formal.SHIGURE.Part4.Ariadne.TowerComposeData
import Formal.SHIGURE.Part4.Ariadne.TowerNativeData

/-! # Composition at all four degrees in Construction 11.20 -/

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

variable (L : Layout K) (S : Set L.Candidate)
  (h : Preserves T H H') (k : Preserves U H' H'')

/-- The comparison on degree 0 cochains composes cell by cell. -/
theorem map0_comp (T : Triple p q p' q' X Y) (U : Triple p' q' p'' q'' Y Z)
    (R' : Selection p' q' Y) (R'' : Selection p'' q'' Z) (a : R.C0) :
    map0 (comp T U) R R'' a = map0 U R' R'' (map0 T R R' a) :=
  funext fun x => phi_comp T U R' R'' (a x)

/-- The comparison on degree 1 cochains composes cell by cell. -/
theorem map1_comp (T : Triple p q p' q' X Y) (U : Triple p' q' p'' q'' Y Z)
    (R' : Selection p' q' Y) (R'' : Selection p'' q'' Z) (a : R.C1) :
    map1 (comp T U) R R'' a = map1 U R' R'' (map1 T R R' a) :=
  funext fun x => phi_comp T U R' R'' (a x)

/-- The comparison on degree 2 cochains composes cell by cell. -/
theorem map2_comp (T : Triple p q p' q' X Y) (U : Triple p' q' p'' q'' Y Z)
    (R' : Selection p' q' Y) (R'' : Selection p'' q'' Z) (K : Cells V) (a : R.C2 K) :
    map2 (comp T U) R R'' K a = map2 U R' R'' K (map2 T R R' K a) :=
  funext fun x => phi_comp T U R' R'' (a x)

/-- The comparison on degree 3 cochains composes cell by cell. -/
theorem map3_comp (T : Triple p q p' q' X Y) (U : Triple p' q' p'' q'' Y Z)
    (R' : Selection p' q' Y) (R'' : Selection p'' q'' Z) (K : Cells V) (a : R.C3 K) :
    map3 (comp T U) R R'' K a = map3 U R' R'' K (map3 T R R' K a) :=
  funext fun x => phi_comp T U R' R'' (a x)

/-- The comparison on the entire scoped complex composes in every degree. -/
theorem Preserves.component_comp (n : ℕ) (a : L.terms R S n) :
    (h.comp k).component L S n a = k.component L S n (h.component L S n a) := by
  match n with
  | 0 => exact congrArg ULift.up (Subtype.ext (map0_comp T U R' R'' a.down.val))
  | 1 => exact congrArg ULift.up (Subtype.ext (map1_comp T U R' R'' a.down.val))
  | 2 => exact congrArg ULift.up (Subtype.ext (map2_comp T U R' R'' K a.down.val))
  | 3 => exact congrArg ULift.up (Subtype.ext (map3_comp T U R' R'' K a.down.val))
  | _ + 4 => rfl

end SHIGURE.Ariadne.TowerMap
