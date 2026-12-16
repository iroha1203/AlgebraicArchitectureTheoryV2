import Formal.SHIGURE.Part4.Ariadne.UnifyProject
import Formal.SHIGURE.Part4.Ariadne.PatchGluing

/-! # Gluing objects of the strict composition in (11.8)

## Implementation notes

Decode each entire local point, including its private coordinate. Agreement
of the public entries suffices to apply Theorem 11.6 to these repairs at
full permission. Each forbidden edge occurs in a member of the cover, so
its local zero test supplies the missing equality of global operations.
-/

noncomputable section
namespace SHIGURE.Ariadne.Unify
open Assembly Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
variable {S : Set L.Candidate}

/-- The overlap remembers precisely the retained corrections of both repairs. -/
private theorem restrict_eq_of_edge {P U W : Closed K}
    (A : LocalRepair H P U) (B : LocalRepair H P W)
    (h : ∀ (d : Edge V) (hi : d ∈ U.edges) (hj : d ∈ W.edges),
      A.solve.h.val ⟨d, hi⟩ = B.solve.h.val ⟨d, hj⟩) :
    A.restrict (U.inter_left W) = B.restrict (U.inter_right W) := by
  apply (localRepairEquiv H P (U.inter W)).injective
  apply LocalSolution.ext
  change (A.restrict (U.inter_left W)).solve.h = (B.restrict (U.inter_right W)).solve.h
  rw [Patch.edge_restrict, Patch.edge_restrict]
  apply Subtype.ext
  funext d
  exact h d.val d.property.1 d.property.2

variable (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))

include cover in
/-- A local public zero fixes the actual operation of the glued repair. -/
private theorem forbidden_of_allowed (a : Glue C S) (A : Repair H L Set.univ)
    (hA : ∀ i, LocalRepair.ofGlobal A (C i).U = (C i).get.obj (a.point i))
    (d : L.Candidate) (hd : d ∉ S) : A.op d.val = R.base d.val := by
  obtain ⟨i, hi⟩ := cover.edges d.val
  have hz := ((C i).allowed_iff S (a.point i)).mp (a.allowed i) d hi hd
  rw [← hA i, Patch.edge_project] at hz
  rw [← A.adjusted_coord, R.adjusted_eq_base]
  exact hz

include cover in
/-- Every family in (11.8) comes from a repair at the prescribed scope,
with all private coordinates recovered by the local inverse. -/
theorem coordinates_surjective :
    Function.Surjective (coordinates C outside S).obj := by
  intro a
  have h := (agree_iff C outside a.point).mp a.agree
  obtain ⟨A, hA, _⟩ := Patch.glue_repairs L (fun i => (C i).U) cover
    (fun i => (C i).get.obj (a.point i)) (fun i j => restrict_eq_of_edge _ _ (h i j))
  refine ⟨⟨A.lift, A.op, A.over, A.factor, A.face, A.fixed,
    forbidden_of_allowed C cover a A hA⟩, ?_⟩
  apply Glue.ext
  funext i
  change (C i).put.obj (LocalRepair.ofGlobal A (C i).U) = a.point i
  rw [hA i, Chart.put_get]

end SHIGURE.Ariadne.Unify
