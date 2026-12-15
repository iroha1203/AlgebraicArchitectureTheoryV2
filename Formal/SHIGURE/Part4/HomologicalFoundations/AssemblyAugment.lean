import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyFill
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyFlip
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyKernel

/-! # The augmented assembly lemma in both directions (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Grid
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {K : Grid R} {C : ChainComplex (ModuleCat.{u} R) ℕ}

/-- Exact augmented columns identify the total complex with the target
of the augmentation up to quasi-isomorphism. -/
theorem quasiIso_augment (a : ∀ i, K.cell i 0 →ₗ[R] C.X i)
    (hh : ∀ i x, a i (K.h i 0 x) = (C.d (i+1) i) (a (i+1) x))
    (hs : ∀ i, Function.Surjective (a i))
    (hb : ∀ i, Function.Exact (K.v i 0) (a i))
    (hp : ∀ i j, Function.Exact (K.v i (j+1)) (K.v i j)) :
    QuasiIso (augment a hh (fun i => (hb i).apply_apply_eq_zero)) := by
  apply quasiIso_of_kernel _ (edge_surjective a hs)
  intro n x ha hc
  have hx : ∀ m (h : n = m+1), K.differential m (h ▸ (show K.diagonal n from x)) = 0 := by
    intro m h
    subst n
    have eq := hc m rfl
    rw [total_d] at eq
    exact eq
  rw [total_d]
  exact fill_columns a hh hb hp n (n+1) le_rfl x ha hx
    (fun p q h => (show K.diagonal n from x).property p q (by omega))

/-- Augment in the other direction after the signed transposition. -/
def rowAugment (a : ∀ j, K.cell 0 j →ₗ[R] C.X j)
    (hv : ∀ j x, a j (K.v 0 j x) = (C.d (j+1) j) (a (j+1) x))
    (hh : ∀ j x, a j (K.h 0 j x) = 0) : K.total ⟶ C :=
  K.transpose.hom ≫ augment (K := K.flip) a hv hh

/-- Along the vertical axis the sign of the transposition is one. -/
theorem rowAugment_apply (a : ∀ j, K.cell 0 j →ₗ[R] C.X j)
    (hv : ∀ j x, a j (K.v 0 j x) = (C.d (j+1) j) (a (j+1) x))
    (hh : ∀ j x, a j (K.h 0 j x) = 0) (n : ℕ) (x : K.diagonal n) :
    (rowAugment a hv hh).f n x = a n (x.val 0 n) := by
  change a n ((-1 : R)^(n*0) • x.val 0 n) = _
  rw [Nat.mul_zero, pow_zero, one_smul]

/-- Exact augmented rows also give a quasi-isomorphism. -/
theorem quasiIso_rowAugment (a : ∀ j, K.cell 0 j →ₗ[R] C.X j)
    (hv : ∀ j x, a j (K.v 0 j x) = (C.d (j+1) j) (a (j+1) x))
    (hs : ∀ j, Function.Surjective (a j))
    (hb : ∀ j, Function.Exact (K.h 0 j) (a j))
    (hp : ∀ j i, Function.Exact (K.h (i+1) j) (K.h i j)) :
    QuasiIso (rowAugment a hv (fun j => (hb j).apply_apply_eq_zero)) := by
  have := quasiIso_augment (K := K.flip) a hv hs hb hp
  unfold rowAugment
  infer_instance

end SHIGURE.Transitivity.Grid
