import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyAugment

/-! # Degreewise behavior of both augmentations in Appendix C.1, comparison 3

An augmentation reads one end of each diagonal. Surjectivity on that axis
suffices for surjectivity on the total complex. In positive degree the other
end can contribute a nonzero summand to the kernel.
-/

namespace SHIGURE.Transitivity.Grid

universe u
variable {R : Type u} [CommRing R] {K : Grid R} {C : ChainComplex (ModuleCat.{u} R) ℕ}

/-- For the column comparison in C.1, `augment` lifts every element through
the surjective augmentation of the corresponding column. -/
theorem augment_surjective (a : ∀ i, K.cell i 0 →ₗ[R] C.X i)
    (hh : ∀ i x, a i (K.h i 0 x) = (C.d (i+1) i) (a (i+1) x))
    (hv : ∀ i x, a i (K.v i 0 x) = 0)
    (hs : ∀ i, Function.Surjective (a i)) (n : ℕ) :
    Function.Surjective ((augment a hh hv).f n) :=
  edge_surjective a hs n

/-- For the other comparison in C.1, a preimage under the row augmentation
placed on the vertical axis gives a preimage under `rowAugment`. -/
theorem rowAugment_surjective (a : ∀ j, K.cell 0 j →ₗ[R] C.X j)
    (hv : ∀ j x, a j (K.v 0 j x) = (C.d (j+1) j) (a (j+1) x))
    (hh : ∀ j x, a j (K.h 0 j x) = 0)
    (hs : ∀ j, Function.Surjective (a j)) (n : ℕ) :
    Function.Surjective ((rowAugment a hv hh).f n) := by
  intro y
  obtain ⟨x, hx⟩ := hs n y
  refine ⟨K.single (Nat.zero_add n) x, ?_⟩
  rw [rowAugment_apply, single_same, hx]

/-- Two distinct values in a cell ignored by a coordinate map give distinct
`single` chains with the same image. This applies to both C.1 augmentations. -/
private theorem not_injective_of_other_cell {n i j p q : ℕ} {M : Type u}
    (e : i+j = n) (h : p ≠ i ∨ q ≠ j) [Nontrivial (K.cell i j)]
    (f : K.diagonal n → M) (a : K.cell p q → M)
    (hf : ∀ x, f x = a (x.val p q)) : ¬ Function.Injective f := by
  intro hinj
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (K.cell i j)
  have he : K.single e x = K.single e y := by
    apply hinj
    rw [hf, hf, single_other K e x h, single_other K e y h]
  apply hxy
  rw [← single_same K e x, he, single_same]

/-- A nonzero cell on the vertical axis in positive degree gives a
nontrivial kernel for the column augmentation `augment` of C.1. -/
theorem augment_not_injective (a : ∀ i, K.cell i 0 →ₗ[R] C.X i)
    (hh : ∀ i x, a i (K.h i 0 x) = (C.d (i+1) i) (a (i+1) x))
    (hv : ∀ i x, a i (K.v i 0 x) = 0) (n : ℕ) [Nontrivial (K.cell 0 (n+1))] :
    ¬ Function.Injective ((augment a hh hv).f (n+1)) :=
  not_injective_of_other_cell (K := K) (p := n+1) (q := 0)
    (Nat.zero_add (n+1)) (Or.inl (Nat.succ_ne_zero n))
    ((augment a hh hv).f (n+1)) (a (n+1)) (fun _ => rfl)

/-- A nonzero cell on the horizontal axis in positive degree gives a
nontrivial kernel for the row augmentation `rowAugment` of C.1. -/
theorem rowAugment_not_injective (a : ∀ j, K.cell 0 j →ₗ[R] C.X j)
    (hv : ∀ j x, a j (K.v 0 j x) = (C.d (j+1) j) (a (j+1) x))
    (hh : ∀ j x, a j (K.h 0 j x) = 0) (n : ℕ) [Nontrivial (K.cell (n+1) 0)] :
    ¬ Function.Injective ((rowAugment a hv hh).f (n+1)) :=
  not_injective_of_other_cell (K := K) (p := 0) (q := n+1)
    (Nat.add_zero (n+1)) (Or.inr (Nat.succ_ne_zero n))
    ((rowAugment a hv hh).f (n+1)) (a (n+1)) (rowAugment_apply a hv hh (n+1))

end SHIGURE.Transitivity.Grid
