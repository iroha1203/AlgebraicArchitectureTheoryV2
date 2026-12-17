import Formal.SHIGURE.Part4.Ariadne.TowerNativeData

/-! # Comparison without changing universes in Construction 11.20 -/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory Quiver
universe u v w t i j m n s r w' i' j' m' n'
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y z : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}

variable {T : Triple p q p' q' X Y} (L : Layout K) (S : Set L.Candidate)

/-- The map between the original complexes at a common hom universe. -/
def Preserves.native (h : Preserves T H H') : L.scopedComplex H S ⟶ L.scopedComplex H' S :=
  (h.comparison L S).native

/-- All components can be read on the original lifted coordinates. -/
theorem Preserves.native_apply (h : Preserves T H H') (n : ℕ) (b : L.terms R S n) :
    (h.native L S).f n b = h.component L S n b := rfl

/-- In a common universe the square uses the original inclusion maps. -/
theorem Preserves.native_natural (h : Preserves T H H') {S' : Set L.Candidate}
    (a : S ⊆ S') :
    L.scopeMap H a ≫ h.native L S' = h.native L S ≫ L.scopeMap H' a := by
  apply HomologicalComplex.hom_ext
  intro n
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext (h.natural L S a n))

end SHIGURE.Ariadne.TowerMap
