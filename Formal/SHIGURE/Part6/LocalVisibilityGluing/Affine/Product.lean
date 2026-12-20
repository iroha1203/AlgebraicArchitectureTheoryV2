import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Solutions
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Block

/-! # Computing the product of local solution sets

Proposition 20.26, the matrix `T` and the map back to the original tuples.

## Implementation notes

The parameter of the product is a single vector in block coordinates.
To recover a family from a parameter we split it into its blocks and
apply the individual local parametrizations. Surjectivity is used only
in proofs about arbitrary families, never to extract a counterexample.
-/

namespace SHIGURE.LocalVisibility.Affine.Data

open Matrix Smith
universe r i d
variable {R : Type r} [CommRing R] {I : Type i} [Fintype I] [LinearOrder I]
variable {E : Type d} (D : Data R I E)

/-- Pack the original solution coordinates as the single vector used in
the equations of Proposition 20.26. -/
def packFamily (x : ∀ i, D.F i) : Fin (size D.n) → R :=
  pack D.n fun i => (x i).val.val

/-- Packing the coordinates forgets no information about local solutions. -/
theorem packFamily_injective : Function.Injective D.packFamily := by
  intro x y h
  funext i
  exact Subtype.ext (Subtype.ext ((pack_eq_iff D.n).mp h i))

variable [IsDomain R] [DecidableEq R] (s : Strategy R)

/-- The product generator matrix `T` of Proposition 20.26. -/
def generators : Mat R (size D.n) (size (D.k s)) := blocks (D.k s) (D.dirs s)

/-- Turn a computed parameter back into a tuple of actual local solutions. -/
def reconstruct (a : ∀ i, D.F i) (t : Fin (size (D.k s)) → R) : ∀ i, D.F i :=
  fun i => D.localPoint s i (a i) (unpack (D.k s) t i)

/-- The recovered tuple has exactly the computed affine coordinates. -/
theorem packFamily_reconstruct (a : ∀ i, D.F i) (t : Fin (size (D.k s)) → R) :
    D.packFamily (D.reconstruct s a t) = D.packFamily a + D.generators s *ᵥ t := by
  rw [generators, blocks_mulVec]
  rfl

/-- The reconstructed tuples cover the entire product of the local sets. -/
theorem reconstruct_surjective (a : ∀ i, D.F i) :
    Function.Surjective (D.reconstruct s a) := by
  intro x
  obtain ⟨t, ht⟩ := Function.Surjective.piMap (fun i => D.localPoint_surjective s i (a i)) x
  refine ⟨pack (D.k s) t, ?_⟩
  unfold reconstruct
  rw [unpack_pack]
  exact ht

/-- Proposition 20.26. The product of local solution sets in these
coordinates is exactly the computed translate of the image of `T`. -/
theorem mem_product_iff (a : ∀ i, D.F i) (y : Fin (size D.n) → R) :
    y ∈ Set.range D.packFamily ↔ ∃ t, y = D.packFamily a + D.generators s *ᵥ t := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨t, rfl⟩ := D.reconstruct_surjective s a x
    exact ⟨t, D.packFamily_reconstruct s a t⟩
  · rintro ⟨t, rfl⟩
    exact ⟨D.reconstruct s a t, D.packFamily_reconstruct s a t⟩

end SHIGURE.LocalVisibility.Affine.Data
