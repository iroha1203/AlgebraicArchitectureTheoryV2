import Formal.SHIGURE.Part4.Ariadne.TowerNativeMap
import Formal.SHIGURE.Part4.Ariadne.TowerScopeDiff
import Formal.SHIGURE.Part4.Ariadne.ScopeArrow

/-! # Degreewise comparison of actual scoped complexes in Construction 11.20 -/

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

variable {T : Triple p q p' q' X Y} (L : Layout K) (S : Set L.Candidate)

/-- The universe lifts of the four maps, followed by the trivial map. -/
def Preserves.component (h : Preserves T H H') :
    ∀ n : ℕ, L.terms R S n →+ L.terms R' S n
  | 0 => AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((h.scoped0 L S).comp AddEquiv.ulift.toAddMonoidHom)
  | 1 => AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((scoped1 L S T R R').comp AddEquiv.ulift.toAddMonoidHom)
  | 2 => AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((fixed2 T R R' L.P).comp AddEquiv.ulift.toAddMonoidHom)
  | 3 => AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((fixed3 T R R' L.P).comp AddEquiv.ulift.toAddMonoidHom)
  | _ + 4 => 0

/-- The squares include the map to the zero group and all subsequent degrees. -/
theorem Preserves.square (h : Preserves T H H') (n : ℕ) (a : L.terms R S n) :
    L.maps R' S n (h.component L S n a) =
      h.component L S (n + 1) (L.maps R S n a) := by
  match n with
  | 0 => exact congrArg ULift.up (h.scoped_d0 L S a.down).symm
  | 1 => exact congrArg ULift.up (h.scoped_d1 L S a.down).symm
  | 2 => exact congrArg ULift.up (h.scoped_d2 L a.down).symm
  | _ + 3 => rfl

/-- The comparison on the full nonnegative complexes from (11.4). -/
def Preserves.comparison (h : Preserves T H H') :
    Comparison (L.scopedComplex H S) (L.scopedComplex H' S) where
  app := h.component L S
  square n a := by
    rw [L.scoped_d, L.scoped_d]
    exact h.square L S n a

/-- Compatibility with allowing additional candidates in every degree. -/
theorem Preserves.natural (h : Preserves T H H') {S' : Set L.Candidate}
    (a : S ⊆ S') (n : ℕ) (b : L.terms R S n) :
    h.component L S' n ((L.scopeMap H a).f n b) =
      (L.scopeMap H' a).f n (h.component L S n b) := by
  match n with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

end SHIGURE.Ariadne.TowerMap
