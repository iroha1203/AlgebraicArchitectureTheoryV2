import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverData
import Mathlib.Data.Set.Finite.Lemmas

/-! # Every Čech intersection is a closed subpresentation -/

noncomputable section
namespace SHIGURE.Ariadne.CellCover
open CategoryTheory Opposite Quiver Cech
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  {I : Type} (U : I → Closed K)


/-- Start with any one closed piece and successively intersect it with
the members of a finite family. No nonemptiness of the result is needed. -/
theorem meet (W : Closed K) (S : Set I) (h : S.Finite) :
    ∃ Z : Closed K, names Z = names W ∩ ⋂ i ∈ S, sets U i := by
  induction S, h using Set.Finite.induction_on with
  | empty => exact ⟨W,by simp⟩
  | @insert i S _ _ ih =>
    obtain ⟨Z,hZ⟩ := ih
    refine ⟨Z.inter (U i),?_⟩
    rw [inter,hZ,Set.biInter_insert]
    exact Set.inter_right_comm _ _ _ |>.trans (Set.inter_assoc _ _ _)

variable [Finite I]

/-- Recover the closed presentation for the actual underlying set. -/
theorem exists_part (A : Region (sets U)) : ∃ W : Closed K, names W = A.val := by
  obtain ⟨A,S,⟨i,hi⟩,rfl⟩ := A
  obtain ⟨W,h⟩ := meet U (U i) S (Set.toFinite S)
  refine ⟨W,h.trans (Set.inter_eq_self_of_subset_right ?_)⟩
  exact Set.iInter₂_subset i hi

/-- A single closed part per region, independent of any simplex used to label it. -/
def part (A : Region (sets U)) : Closed K := (exists_part U A).choose

/-- The decoding retains exactly the given named cells. -/
theorem names_part (A : Region (sets U)) : names (part U A) = A.val :=
  (exists_part U A).choose_spec

/-- Ordinary inclusion of the underlying sets gives all four inclusions. -/
theorem inclusion {A B : Region (sets U)} (h : A ≤ B) : (part U A).Sub (part U B) := by
  rw [← sub,names_part,names_part]
  exact h

end SHIGURE.Ariadne.CellCover
