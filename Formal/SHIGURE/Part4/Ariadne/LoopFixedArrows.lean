import Formal.SHIGURE.Part4.Ariadne.LoopFixedData
import Formal.SHIGURE.Part4.Ariadne.ClassifyDifference

/-! # Only identity comparisons remain with both vertices fixed in Example 11.17 -/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open AffineTower Quiver

open CategoryTheory
variable (S : Set design.Candidate)

/-- Both components of every comparison are prescribed. -/
theorem pinned_unique (a b : Pinned S) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => Reident.ext fun x => (f.fixed x trivial).trans (g.fixed x trivial).symm⟩

/-- Every local square now identifies the actual operations. -/
theorem pinned_eq {a b : Pinned S} (g : a ⟶ b) : a = b := by
  apply Repair.ext
  funext d
  have h := g.square d
  rw [g.fixed _ trivial,g.fixed _ trivial] at h
  change a.op d ≫ 𝟙 _ = 𝟙 _ ≫ b.op d at h
  rwa [Category.comp_id, Category.id_comp] at h

/-- Each automorphism group is trivial. -/
def pinnedAut (a : Pinned S) : Unique (Aut a) where
  default := 1
  uniq _ := Aut.ext ((pinned_unique S a a).allEq _ _)

/-- The nine actual objects remain distinct even after taking classes. -/
def pinnedClasses : Quotient (isIsomorphicSetoid (Pinned S)) ≃ Pinned S where
  toFun := Quotient.lift id fun _ _ ⟨e⟩ => pinned_eq S e.hom
  invFun a := Quotient.mk _ a
  left_inv q := Quotient.inductionOn q fun _ => rfl
  right_inv _ := rfl

end SHIGURE.Ariadne.DoubleLoop
