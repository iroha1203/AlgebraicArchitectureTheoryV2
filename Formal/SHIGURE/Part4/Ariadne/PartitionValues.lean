import Formal.SHIGURE.Part4.Ariadne.PartitionEquivalence

/-! # Public edge values and permission tests in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Partition
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k] (L : Layout K) (O : Set (Edge V))
  (U : Closed K) (R : Selection p q X) [∀ x, Module k (R.A x)]

/-- Read the private projection on its support. -/
theorem private_value (a : Space.C1 k L.P U R) (e : U.edges)
    (hi : e.val ∈ internalEdges L O) :
    ((split k L O U R a).1).val.val e = a.val e :=
  mask_mem k L U R _ a e hi

/-- Every candidate remains visible under the original name. -/
theorem candidate_value (a : Space.C1 k L.P U R) (e : U.edges)
    (hc : e.val ∈ L.candidates) :
    ((split k L O U R a).2).val.val e = a.val e :=
  mask_mem k L U R (publicEdges L O) a e (.inl hc)

/-- The internal component vanishes at every externally shared edge,
even when the shared edge is fixed. -/
theorem private_zero_shared (a : Private k L O U R) (e : U.edges) (he : e.val ∈ O) :
    a.val.val e = 0 :=
  a.property e (fun h => h.2 he)

/-- The public projection agrees at all shared edges, including fixed zeros. -/
theorem shared_value (a : Space.C1 k L.P U R) (e : U.edges)
    (he : e.val ∈ O) : ((split k L O U R a).2).val.val e = a.val e := by
  have h := congrFun (congrArg Subtype.val (sum_masks k L O U R a)) e
  change ((split k L O U R a).1).val.val e + ((split k L O U R a).2).val.val e = _ at h
  rwa [private_zero_shared k L O U R _ e he, zero_add] at h

/-- The reconstructed value at a candidate depends only on its public coordinate. -/
theorem join_candidate (a : Private k L O U R) (b : Public k L O U R) (e : U.edges)
    (hc : e.val ∈ L.candidates) :
    ((split k L O U R).symm (a, b)).val e = b.val.val e := by
  rw [← candidate_value k L O U R _ e hc, LinearEquiv.apply_symm_apply]

/-- All permission tests can be run on the same public component. -/
theorem forbidden_iff (S : Set L.Candidate) (a : Space.C1 k L.P U R) :
    (∀ (e : L.Candidate) (h : e.val ∈ U.edges), e ∉ S → a.val ⟨e.val, h⟩ = 0) ↔
      ∀ (e : L.Candidate) (h : e.val ∈ U.edges), e ∉ S →
        ((split k L O U R a).2).val.val ⟨e.val, h⟩ = 0 := by
  apply forall_congr'
  intro e
  apply forall_congr'
  intro h
  rw [candidate_value k L O U R a ⟨e.val, h⟩ e.property]

end SHIGURE.Ariadne.Partition
