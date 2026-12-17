import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverData
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Finite

/-! # Finiteness of the ordered cover in Section 12.4

The finite index set of Theorem 12.5 bounds the Čech degrees and the number
of objects in the intersection diagram of Theorem 12.6. The underlying space
may be infinite, and several tuples can present the same region.
-/

namespace SHIGURE.Cech

universe u v

variable {I : Type u} [Finite I] {X : Type v} (U : I → Set X)

/-- The regions of Theorem 12.6 are the image of the nonempty subsets of the
finite index set under intersection. This construction needs no ordering. -/
instance finiteRegion : Finite (Region U) := by
  refine Finite.of_surjective (fun S : {S : Set I // S.Nonempty} =>
    (⟨⋂ i ∈ S.val, U i, S.val, S.property, rfl⟩ : Region U)) ?_
  rintro ⟨A, S, hS, rfl⟩
  exact ⟨⟨S, hS⟩, rfl⟩

variable [LinearOrder I]

/-- Forgetting the order embeds the degree-`n` tuples of Theorem 12.5 into
the finite type of embeddings into the cover indices. -/
instance finiteSimplex (n : ℕ) : Finite (Simplex I n) :=
  Finite.of_injective _ RelEmbedding.toEmbedding_injective

/-- A degree-`n` tuple uses `n + 1` distinct members of the finite index
set in Theorem 12.5, so there are no tuples at or above its cardinality. -/
theorem isEmpty_simplex_of_card_le {n : ℕ} (h : Nat.card I ≤ n) :
    IsEmpty (Simplex I n) := by
  refine ⟨fun s => ?_⟩
  have hs := Nat.card_le_card_of_injective s s.injective
  rw [Nat.card_fin] at hs
  exact Nat.not_succ_le_self n (hs.trans h)

/-- Sorting a nonempty finite set of indices presents any region of Theorem
12.6 as an ordered overlap, including when the intersection itself is empty. -/
theorem exists_overlap_eq (A : Region U) :
    ∃ (n : ℕ) (s : Simplex I n), overlap U s = A := by
  obtain ⟨A, S, hS, hA⟩ := A
  have hf := Set.toFinite S
  have hp := Finset.card_pos.mpr (hf.toFinset_nonempty.mpr hS)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hr : Set.range (hf.toFinset.orderEmbOfFin hn) = S :=
    (Finset.range_orderEmbOfFin _ hn).trans hf.coe_toFinset
  rw [← hr] at hA
  refine ⟨n, hf.toFinset.orderEmbOfFin hn, Subtype.ext (Eq.trans ?_ hA.symm)⟩
  ext x
  simp only [overlap, Set.mem_setOf_eq, Set.mem_iInter, Set.forall_mem_range]

end SHIGURE.Cech
