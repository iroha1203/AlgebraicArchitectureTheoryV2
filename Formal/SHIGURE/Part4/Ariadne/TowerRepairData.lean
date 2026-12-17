import Formal.SHIGURE.Part4.Ariadne.TowerNativeRaised
import Formal.SHIGURE.Part4.Ariadne.RepairInclusion

/-! # Solution comparison in Construction 11.20 -/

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
  (h : Preserves T H H')

/-- Apply the edge comparison to the signed equation. -/
def Preserves.solution (a : Solution H L S) : Solution H' L S where
  h := scoped1 L S T R R' a.h
  equation := by
    change R'.d1 K (map1 T R R' a.h.val) = -H'.delta
    rw [← h.d1, a.equation, map_neg, h.defect]

/-- Every translation label is sent through the vertex map. -/
def Preserves.solutions : Solution H L S ⥤ Solution H' L S where
  obj := h.solution L S
  map {a b} f := {
    b := h.scoped0 L S f.b
    target := by
      change scoped1 L S T R R' b.h =
        scoped1 L S T R R' a.h + L.d0 R' S (h.scoped0 L S f.b)
      rw [f.target, map_add, h.scoped_d0] }
  map_id _ := Translation.ext (map_zero _)
  map_comp f g := Translation.ext (map_add _ f.b g.b)

/-- The diagram of solution groupoids is natural in the permission set. -/
theorem Preserves.solutions_natural {S' : Set L.Candidate} (a : S ⊆ S') :
    solutionInclusion L H a ⋙ h.solutions L S' =
      h.solutions L S ⋙ solutionInclusion L H' a := rfl

/-- Comparison of actual repairs by the two strict recoveries in Theorem 11.5. -/
def Preserves.repairs : Repair H L S ⥤ Repair H' L S :=
  solveFunctor H L S ⋙ h.solutions L S ⋙ realizeFunctor H' L S

/-- The same comparison on the actual groupoids commutes with inclusions. -/
theorem Preserves.repairs_natural {S' : Set L.Candidate} (a : S ⊆ S') :
    repairInclusion L H a ⋙ h.repairs L S' =
      h.repairs L S ⋙ repairInclusion L H' a := rfl

end SHIGURE.Ariadne.TowerMap
