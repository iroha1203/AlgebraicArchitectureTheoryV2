import Formal.SHIGURE.Part4.Ariadne.PatchData
import Formal.SHIGURE.Part4.Ariadne.SectionsFamily

/-! # Gluing strictly compatible solutions in Theorem 11.6

Coverage of edges determines the relative correction. Coverage of faces
then lets us check its equation locally, since each closed piece contains
both paths of every face it retains.
-/

namespace SHIGURE.Ariadne.Patch
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}

/-- Object gluing in (11.6) after strictification. With all candidates
permitted, the prescribed zeros on the fixed part suffice for the
global support condition, for an arbitrary closed cover. -/
theorem existsUnique_ofGlobal_eq (L : Layout K) {J : Type o} (U : J → Closed K)
    (c : Closed.Covers U) (a : ∀ i, LocalSolution H L.P (U i))
    (hx : ∀ i j, (a i).restrict ((U i).inter_left (U j)) =
      (a j).restrict ((U i).inter_right (U j))) :
    ∃! d : Solution H L Set.univ, ∀ i, LocalSolution.ofGlobal d (U i) = a i := by
  obtain ⟨h, agree, unique⟩ := Piece.existsUnique_project_eq
    (fun e : Edge V => R.A e.2.1) L.P.edges (fun i => (U i).edges) c.edges
    (fun i => (a i).h) (fun i j => congrArg LocalSolution.h (hx i j))
  have support : h.val ∈ L.C1 R Set.univ := by
    rw [L.C1_univ R]
    exact h.property
  have equation : R.d1 K h.val = -H.delta := by
    funext f
    obtain ⟨i, hf⟩ := c.faces f
    have edge : (U i).cut1 R h.val = (a i).h.val := congrArg Subtype.val (agree i)
    have face : (U i).cut2 R (R.d1 K h.val) = (U i).cut2 R (-H.delta) := by
      rw [← (U i).d1_cut R, edge, (a i).equation, map_neg]
      rfl
    exact cut_eq.mp face f hf
  refine ⟨⟨⟨h.val, support⟩, equation⟩, fun i => LocalSolution.ext (agree i), ?_⟩
  intro d hd
  apply Solution.ext
  apply Subtype.ext
  exact congrArg (fun k : L.P.rel1 R => k.val) (unique ⟨d.h.val, d.h.property.1⟩
    (fun i => congrArg LocalSolution.h (hd i)))

end SHIGURE.Ariadne.Patch
