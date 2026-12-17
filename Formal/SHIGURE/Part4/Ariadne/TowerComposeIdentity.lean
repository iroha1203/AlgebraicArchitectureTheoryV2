import Formal.SHIGURE.Part4.Ariadne.TowerComposeData
import Formal.SHIGURE.Part4.Ariadne.TowerNativeData

/-! # Identity law on scoped complexes in Construction 11.20 -/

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

/-- Identity on degree 0 cochains. -/
theorem map0_id (a : R.C0) :
    map0 (identity p q X) R R a = a :=
  funext fun x => phi_identity (a x)

/-- Identity on degree 1 cochains. -/
theorem map1_id (a : R.C1) :
    map1 (identity p q X) R R a = a :=
  funext fun x => phi_identity (a x)

/-- Identity on degree 2 cochains. -/
theorem map2_id (K : Cells V) (a : R.C2 K) :
    map2 (identity p q X) R R K a = a :=
  funext fun x => phi_identity (a x)

/-- Identity on degree 3 cochains. -/
theorem map3_id (K : Cells V) (a : R.C3 K) :
    map3 (identity p q X) R R K a = a :=
  funext fun x => phi_identity (a x)

/-- The trivial group in the tail is also preserved. -/
theorem component_id (H : Frame K R) (n : ℕ) (a : L.terms R S n) :
    (preserves_identity H).component L S n a = a := by
  match n with
  | 0 => exact congrArg ULift.up (Subtype.ext (map0_id a.down.val))
  | 1 => exact congrArg ULift.up (Subtype.ext (map1_id a.down.val))
  | 2 => exact congrArg ULift.up (Subtype.ext (map2_id K a.down.val))
  | 3 => exact congrArg ULift.up (Subtype.ext (map3_id K a.down.val))
  | _ + 4 => exact @Subsingleton.elim PUnit inferInstance _ _

end SHIGURE.Ariadne.TowerMap
