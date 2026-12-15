import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeBack

/-! # The second quasi-isomorphism of inner totals (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Bridge
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Grid AlgebraicTopology Opposite Simplicial
variable {B : CommAlgCat.{u} k} (f : B →ₐ[k] A) (i : ℕ)

/-- In each new degree the second projection reads the augmentation of
the original vertical resolution. -/
theorem back_eq (n : ℕ) :
    back (Relabel.vertical f i) n = ((Relabel.arrow f i).app (op ⦋n⦌)).hom := rfl

/-- Surjectivity at the augmented vertex. -/
theorem back_onto (n : ℕ) : Function.Surjective (back (Relabel.vertical f i) n) := by
  rw [back_eq]
  exact Relabel.arrow_surjective f i n

/-- Exactness at the original vertex in each new degree. -/
theorem back_zero (n : ℕ) :
    Function.Exact (((double A).obj (Relabel.vertical f i)).h 0 n)
      (back (Relabel.vertical f i) n) := by
  rw [line_d, back_eq]
  exact Relabel.column_zero f i n

/-- Exactness in higher degrees of the original vertical resolution. -/
theorem back_succ (n j : ℕ) :
    Function.Exact (((double A).obj (Relabel.vertical f i)).h (j+1) n)
      (((double A).obj (Relabel.vertical f i)).h j n) := by
  rw [line_d, line_d]
  exact Relabel.column_succ f i n j

/-- The second projection is onto in all degrees. -/
theorem standard_surjective (n : ℕ) :
    Function.Surjective ((toStandard (Relabel.vertical f i)).f n) :=
  rowAugment_surjective (K := (double A).obj (Relabel.vertical f i))
    (C := standard A) (back _) (back_v _) (back_h _) (back_onto f i) n

/-- The inner total also computes the absolute complex over k. -/
theorem standard_quasiIso : QuasiIso (toStandard (Relabel.vertical f i)) :=
  quasiIso_rowAugment (K := (double A).obj (Relabel.vertical f i))
    (C := standard A) (back _) (back_v _) (back_onto f i) (back_zero f i) (back_succ f i)

end SHIGURE.Transitivity.Bridge
