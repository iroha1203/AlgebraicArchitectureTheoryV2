import Formal.SHIGURE.Part4.Ariadne.BlockStepProjection

/-! # Identifying one assembly with the comparison of covers in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.BlockStep
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Recode
variable {W : Closed K} {S T : Set L.Candidate}
open Reassemble Unify
variable {I J' : Type*}
  (C : J → Chart k L H)
  (out : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))
  (D : J' → Chart k L H)
  (out' : ∀ i j, j ≠ i → (D j).U.edges ⊆ (D i).O)
  (cov' : Closed.Covers (fun j => (D j).U))
  (r : I → J) (j : J')
  (localOut : ∀ i i', i' ≠ i → (C (r i')).U.edges ⊆ (C (r i)).O)
  (hc : Closed.union (fun i => (C (r i)).U) = (D j).U)

/-- First changing the whole cover and then separating one parent
recovers exactly the original children, on both objects and arrows. -/
theorem change_separate (S : Set L.Candidate) :
    changeTo (charts C out cover S) (charts D out' cov' S) ⋙ member D S j ⋙
      separate (fun i => C (r i)) localOut (D j) hc S = select C S r := by
  change (charts C out cover S).get ⋙ (coordinates D out' S ⋙ member D S j ⋙
    separate (fun i => C (r i)) localOut (D j) hc S) = _
  rw [project_separate C out D out' r j localOut hc]
  change ((charts C out cover S).get ⋙ (charts C out cover S).put) ⋙ select C S r = _
  rw [(charts C out cover S).get_put]
  rfl

/-- Cancel the local inverse before unfolding any chart. -/
private theorem via_inverse {A B M N : Type*} [Category A] [Category B]
    [Category M] [Category N] (F : A ⥤ B) (G : B ⥤ M) (U : M ⥤ N) (W : N ⥤ M)
    (T : A ⥤ N) (h : F ⋙ G ⋙ U = T) (inv : U ⋙ W = 𝟭 _) :
    F ⋙ G = T ⋙ W := by
  rw [← h]
  change _ = F ⋙ G ⋙ (U ⋙ W)
  rw [inv]
  rfl

/-- The parent obtained by the actual assembly step is exactly its component
in the whole comparison. No use is made of disjointness of the cell sets. -/
theorem change_assemble (S : Set L.Candidate) :
    changeTo (charts C out cover S) (charts D out' cov' S) ⋙ member D S j =
      select C S r ⋙ assemble (fun i => C (r i)) localOut (D j) hc S :=
  via_inverse (changeTo (charts C out cover S) (charts D out' cov' S)) (member D S j)
    (separate (fun i => C (r i)) localOut (D j) hc S)
    (assemble (fun i => C (r i)) localOut (D j) hc S) (select C S r)
    (change_separate C out cover D out' cov' r j localOut hc S)
    (separate_assemble (fun i => C (r i)) localOut (D j) hc S)

end SHIGURE.Ariadne.BlockStep
