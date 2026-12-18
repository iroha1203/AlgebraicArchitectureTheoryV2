import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionArrows
import Formal.SHIGURE.Part4.Ariadne.RepairInclusion

/-! # Recovering reidentifications in every permission set -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Quiver Ariadne
universe i j m n s
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
variable (c : Cover K) {H : Frame K R} (L : Layout K) (S : Set L.Candidate)

variable (A B : Repair H L S)

/-- The endpoints keep the forbidden operations, so the edge squares
already express the restrictions on vertex labels. -/
abbrev PermittedArrows :=
  Arrows c L ((repairInclusion L H (Set.subset_univ S)).obj A)
    ((repairInclusion L H (Set.subset_univ S)).obj B)

/-- Between permitted endpoints no new arrows arise on enlargement.
In particular, forbidden edges do not require trivial vertex labels. -/
def keepArrows : (A ⟶ B) ≃
    ((repairInclusion L H (Set.subset_univ S)).obj A ⟶
      (repairInclusion L H (Set.subset_univ S)).obj B) where
  toFun := (repairInclusion L H (Set.subset_univ S)).map
  invFun f := { app := f.app, fixed := f.fixed, square := f.square }
  left_inv _ := Reident.ext fun _ => rfl
  right_inv _ := Reident.ext fun _ => rfl

/-- Recover the unique reidentification from the local arrows. -/
def permittedArrows : (A ⟶ B) ≃ PermittedArrows c L S A B :=
  (keepArrows L S A B).trans
    (Equiv.ofBijective (restrictArrow c L)
      ((Function.bijective_iff_existsUnique _).mpr (exists_arrow c L)))

/-- The compatible arrows are precisely the translations of Theorem 11.5
in the original degree-zero group with its full edge constraints. -/
def translations : PermittedArrows c L S A B ≃ (A.solve ⟶ B.solve) :=
  (permittedArrows c L S A B).symm.trans (reidentEquiv A B)

end SHIGURE.Exhaustion
