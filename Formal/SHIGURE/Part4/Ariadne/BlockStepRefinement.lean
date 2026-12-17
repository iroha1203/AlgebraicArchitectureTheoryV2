import Formal.SHIGURE.Part4.Ariadne.BlockStepData
import Formal.SHIGURE.Part4.Ariadne.PatchComposition

/-! # Local computation of a cover refinement in Theorem 11.7

## Implementation notes

A private edge of the parent may be shared in the refined cover.
Projecting the public coordinates alone would lose its value. Recover
the operations by (11.9) before restriction, keeping the full groupoid
of permitted points so that the labels in (11.10) restrict as well.
-/

noncomputable section
namespace SHIGURE.Ariadne.BlockStep
open Assembly Recode Unify
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}

/-- Local refinement in step 4. Each forbidden candidate in the child
inherits its original operation from the containing member. -/
def subchart (A B : Chart k L H) (h : B.U.Sub A.U) (S : Set L.Candidate) :
    A.Scoped S ⥤ B.Scoped S :=
  ObjectProperty.lift (B.Allowed S)
    (ObjectProperty.ι (A.Allowed S) ⋙ A.get ⋙ Patch.restrict H L.P h ⋙ B.put) fun a =>
      (Regional.put_allowed S B ((A.get.obj a.obj).restrict h)).mpr fun d hd hn =>
        ((A.get.obj a.obj).restrict_op h ⟨d.val, hd⟩).trans
          ((Regional.public_allowed S A a.obj).mp a.property d (h.2.1 hd) hn)

/-- Projection in (11.8) through a containing chart restricts the same
operations and vertex labels as direct projection into the child. -/
theorem project_subchart (A B : Chart k L H) (h : B.U.Sub A.U) (S : Set L.Candidate) :
    project A S ⋙ A.get ⋙ Patch.restrict H L.P h ⋙ B.put = project B S := by
  change Unify.restrict A S ⋙ ((localChart A).put ⋙ (localChart A).get) ⋙
    Patch.restrict H L.P h ⋙ B.put = _
  rw [(localChart A).put_get]
  change repairInclusion L H (Set.subset_univ S) ⋙
    (Patch.project H L A.U ⋙ Patch.restrict H L.P h) ⋙ B.put = _
  rw [Patch.project_comp]
  rfl

variable {J' : Type*}
  (C : J → Chart k L H)
  (out : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))
  (D : J' → Chart k L H)
  (out' : ∀ i j, j ≠ i → (D j).U.edges ⊆ (D i).O)
  (cov' : Closed.Covers (fun j => (D j).U))

/-- Theorem 11.7, step 4. For any choice of containing members, the
comparison of covers acts on each refined member by local restriction.
This also identifies the functors obtained from different such choices. -/
theorem refinement (r : J' → J) (sub : ∀ j, (D j).U.Sub (C (r j)).U)
    (S : Set L.Candidate) (j : J') :
    changeTo (charts C out cover S) (charts D out' cov' S) ⋙ member D S j =
      member C S (r j) ⋙ subchart (C (r j)) (D j) (sub j) S := by
  apply Reassemble.detect_scoped ((D j).Allowed S)
  change (charts C out cover S).get ⋙ project (D j) S = _
  rw [← project_subchart (C (r j)) (D j) (sub j) S]
  change ((charts C out cover S).get ⋙ (charts C out cover S).put) ⋙
    member C S (r j) ⋙ subchart (C (r j)) (D j) (sub j) S ⋙
      ObjectProperty.ι ((D j).Allowed S) = _
  rw [(charts C out cover S).get_put]
  rfl

include out cover out' cov' in
/-- Two different choices of containing members give equal restricted
functors on the entire strict family. -/
theorem refinement_independent (r t : J' → J)
    (hr : ∀ j, (D j).U.Sub (C (r j)).U) (ht : ∀ j, (D j).U.Sub (C (t j)).U)
    (S : Set L.Candidate) (j : J') :
    member C S (r j) ⋙ subchart (C (r j)) (D j) (hr j) S =
      member C S (t j) ⋙ subchart (C (t j)) (D j) (ht j) S :=
  (refinement C out cover D out' cov' r hr S j).symm.trans
    (refinement C out cover D out' cov' t ht S j)

end SHIGURE.Ariadne.BlockStep
