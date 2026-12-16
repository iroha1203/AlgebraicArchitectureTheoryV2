import Formal.SHIGURE.Part4.Ariadne.PartitionMask

/-! # Splitting the relative edge space in Theorem 11.7

## Implementation notes

An edge in neither support is necessarily fixed. Its relative value
is already zero. This third case matters for the inverse law because
the two factors are indexed by all retained edges.
-/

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

/-- Recover the original correction at every named edge. -/
theorem sum_masks (a : Space.C1 k L.P U R) :
    (mask k L U R (internalEdges L O) a).val +
      (mask k L U R (publicEdges L O) a).val = a := by
  apply Subtype.ext
  funext e
  change (mask k L U R (internalEdges L O) a).val.val e +
    (mask k L U R (publicEdges L O) a).val.val e = a.val e
  by_cases hi : e.val ∈ internalEdges L O
  · rw [mask_mem _ _ _ _ _ _ _ hi, mask_out _ _ _ _ _ _ _ (exclusive L O _ hi), add_zero]
  rw [mask_out _ _ _ _ _ _ _ hi, zero_add]
  by_cases hp : e.val ∈ publicEdges L O
  · exact mask_mem _ _ _ _ _ _ _ hp
  rw [mask_out _ _ _ _ _ _ _ hp]
  have hf : e.val ∈ L.P.edges := by
    by_contra h
    exact ((classified L O _).mp h).elim hi hp
  exact ((mem_relative (fun t : Edge V => R.A t.2.1) L.P.edges _).mp a.property e hf).symm

/-- Strict recovery of both supported subspaces by projection. -/
theorem masks_sum (a : Private k L O U R) (b : Public k L O U R) :
    (mask k L U R (internalEdges L O) (a.val + b.val),
      mask k L U R (publicEdges L O) (a.val + b.val)) = (a, b) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    funext e
    change (mask k L U R (internalEdges L O) (a.val + b.val)).val.val e = a.val.val e
    by_cases hi : e.val ∈ internalEdges L O
    · rw [mask_mem _ _ _ _ _ _ _ hi]
      exact (congrArg (a.val.val e + ·) (b.property e (exclusive L O _ hi))).trans (add_zero _)
    · exact (mask_out _ _ _ _ _ _ _ hi).trans (a.property e hi).symm
  · apply Subtype.ext
    apply Subtype.ext
    funext e
    change (mask k L U R (publicEdges L O) (a.val + b.val)).val.val e = b.val.val e
    by_cases hp : e.val ∈ publicEdges L O
    · rw [mask_mem _ _ _ _ _ _ _ hp]
      have hi := a.property e (fun h => exclusive L O _ h hp)
      exact (congrArg (· + b.val.val e) hi).trans (zero_add _)
    · exact (mask_out _ _ _ _ _ _ _ hp).trans (b.property e hp).symm

/-- The linear decomposition into X and Z before imposing a permission set. -/
def split : Space.C1 k L.P U R ≃ₗ[k] (Private k L O U R × Public k L O U R) :=
  { (mask k L U R (internalEdges L O)).prod (mask k L U R (publicEdges L O)) with
    invFun p := p.1.val + p.2.val
    left_inv := sum_masks k L O U R
    right_inv := fun p => masks_sum k L O U R p.1 p.2 }

/-- Reassembly adds the two disjointly supported corrections. -/
theorem split_symm (a : Private k L O U R) (b : Public k L O U R) :
    (split k L O U R).symm (a, b) = a.val + b.val := rfl

end SHIGURE.Ariadne.Partition
