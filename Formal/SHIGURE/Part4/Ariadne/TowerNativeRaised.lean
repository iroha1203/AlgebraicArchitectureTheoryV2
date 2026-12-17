import Formal.SHIGURE.Part4.Ariadne.TowerNativeData

/-! # Naturality of the native lifted comparison in Construction 11.20 -/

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

/-- The actual cochain map on the two complexes after lifting to a common universe. -/
def Preserves.raised (h : Preserves T H H') :
    enlarge.{_,max u v s r t'} (L.scopedComplex H S) ⟶
      enlarge.{_,max u v s r t} (L.scopedComplex H' S) :=
  (h.comparison L S).raised

/-- Removing the two outer universe lifts recovers the maps of (11.4). -/
theorem Preserves.raised_apply (h : Preserves T H H') (n : ℕ) (x : L.terms R S n) :
    ((h.raised L S).f n (ULift.up x)).down = h.component L S n x := rfl

/-- The comparison commutes with every scope inclusion as an equality of
cochain maps. -/
theorem Preserves.raised_natural (h : Preserves T H H') {S' : Set L.Candidate}
    (a : S ⊆ S') :
    (AddCommGrpCat.uliftFunctor.{max u v s r t'}.mapHomologicalComplex
      (ComplexShape.up ℕ)).map (L.scopeMap H a) ≫ h.raised L S' =
    h.raised L S ≫ (AddCommGrpCat.uliftFunctor.{max u v s r t}.mapHomologicalComplex
      (ComplexShape.up ℕ)).map (L.scopeMap H' a) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun b =>
    congrArg ULift.up (h.natural L S a n b.down))

end SHIGURE.Ariadne.TowerMap
