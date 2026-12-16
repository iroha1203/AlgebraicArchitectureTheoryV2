import Formal.SHIGURE.Part4.Ariadne.PartitionData

/-! # Projections in the edge decomposition of Theorem 11.7

## Implementation notes

Both projections use the same coordinate formula on the relative space.
Keeping the edge names lets us compare candidate values directly across
pieces. Reindexing the two factors would require transporting these values
back to the original edges before matching them.
-/

noncomputable section
namespace SHIGURE.Ariadne.Partition
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k] (L : Layout K)
  (U : Closed K) (R : Selection p q X) [∀ x, Module k (R.A x)]

open scoped Classical in
/-- Project onto either factor of Theorem 11.7 by its support.
Even if the chosen set includes fixed edges, their values remain zero. -/
def mask (S : Set (Edge V)) : Space.C1 k L.P U R →ₗ[k] supported k L U R S where
  toFun a := by
    refine ⟨⟨fun e => if e.val ∈ S then a.val e else 0, ?_⟩, ?_⟩
    · refine (Piece.mem_relative (U := U.edges) (fun e : Edge V => R.A e.2.1)
        L.P.edges _).mpr fun e he => ?_
      have h := (Piece.mem_relative (U := U.edges) (fun e : Edge V => R.A e.2.1)
        L.P.edges a.val).mp a.property e he
      simp only [h, ite_self]
    · intro e h
      change (if e.val ∈ S then a.val e else 0) = 0
      exact if_neg h
  map_add' a b := by
    apply Subtype.ext
    apply Subtype.ext
    funext e
    change (if e.val ∈ S then a.val e + b.val e else 0) =
      (if e.val ∈ S then a.val e else 0) + (if e.val ∈ S then b.val e else 0)
    by_cases h : e.val ∈ S <;> simp [h]
  map_smul' c a := by
    apply Subtype.ext
    apply Subtype.ext
    funext e
    change (if e.val ∈ S then c • a.val e else 0) = c • (if e.val ∈ S then a.val e else 0)
    by_cases h : e.val ∈ S <;> simp [h]

/-- Read a retained coordinate of `mask` at its original edge name in Theorem 11.7. -/
theorem mask_mem (S : Set (Edge V)) (a : Space.C1 k L.P U R) (e : U.edges)
    (h : e.val ∈ S) : (mask k L U R S a).val.val e = a.val e := by
  classical
  change (if e.val ∈ S then a.val e else 0) = a.val e
  exact if_pos h

/-- For the complementary factor of Theorem 11.7, `mask` contributes zero at this edge. -/
theorem mask_out (S : Set (Edge V)) (a : Space.C1 k L.P U R) (e : U.edges)
    (h : e.val ∉ S) : (mask k L U R S a).val.val e = 0 :=
  (mask k L U R S a).property e h

end SHIGURE.Ariadne.Partition
