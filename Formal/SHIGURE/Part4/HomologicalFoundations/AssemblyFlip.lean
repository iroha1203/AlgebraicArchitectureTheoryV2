import Formal.SHIGURE.Part4.HomologicalFoundations.GridTotal
import Mathlib.Algebra.Homology.HomologicalBicomplex

/-!
# Switching the two directions of a resolution in Appendix C.1

## Implementation notes

The transitivity comparison uses both orders of a first quadrant double complex
over the coefficient ring. Use mathlib's flip on bicomplexes and the coordinates
of `Grid.diagonal` on totals. Mathlib's coproduct model for totals would require
transporting the coordinate formulas for the differentials and augmentations.
The sign compensates for moving the signed step from one direction to the other.
-/

noncomputable section
namespace SHIGURE.Transitivity.Grid
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] (K : Grid R)

/-- Mathlib's exchange of the two chain degrees, with the result typed as a
`Grid` so the diagonal and total complex operations apply directly. -/
abbrev flip : Grid R := HomologicalComplex₂.flip K

/-- The degreewise map for the C.1 comparison. Interchanging the coordinates
preserves support on the diagonal of degree `n`. -/
def transposeDiagonal (n : ℕ) : K.diagonal n →ₗ[R] K.flip.diagonal n where
  toFun x := ⟨fun i j => (-1 : R)^(i*j) • x.val j i, by
    intro i j hij
    dsimp only
    rw [x.property j i (by omega), smul_zero]⟩
  map_add' x y := by
    apply Subtype.ext
    funext i j
    exact smul_add ((-1 : R)^(i*j)) (x.val j i) (y.val j i)
  map_smul' a x := by
    apply Subtype.ext
    funext i j
    exact smul_comm ((-1 : R)^(i*j)) a (x.val j i)

/-- Coordinate formula for the signed exchange on a diagonal in C.1. -/
theorem transposeDiagonal_apply (n : ℕ) (x : K.diagonal n) (i j : ℕ) :
    (K.transposeDiagonal n x).val i j = (-1 : R)^(i*j) • x.val j i := rfl

/-- The sign used in the C.1 comparison cancels in pairs over any coefficient ring. -/
private theorem transpose_sign_sq (k : ℕ) : (-1 : R)^k * (-1 : R)^k = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- Inverse law for the degreewise comparison in C.1. -/
theorem transposeDiagonal_transposeDiagonal (n : ℕ) (x : K.diagonal n) :
    K.flip.transposeDiagonal n (K.transposeDiagonal n x) = x := by
  apply Subtype.ext
  funext i j
  change (-1 : R)^(i*j) • ((-1 : R)^(j*i) • x.val i j) = x.val i j
  rw [Nat.mul_comm j i, smul_smul, transpose_sign_sq, one_smul]

/-- Compatibility with the total differential in C.1. The extra sign on
the new vertical step cancels the increment in the second exponent. -/
theorem transposeDiagonal_d (n : ℕ) (x : K.diagonal (n+1)) :
    K.flip.differential n (K.transposeDiagonal (n+1) x) =
      K.transposeDiagonal n (K.differential n x) := by
  apply Subtype.ext
  funext i j
  change K.v j i ((-1 : R)^((i+1)*j) • x.val j (i+1)) +
      (-1 : R)^i • K.h j i ((-1 : R)^(i*(j+1)) • x.val (j+1) i) =
    (-1 : R)^(i*j) • (K.h j i (x.val (j+1) i) + (-1 : R)^j • K.v j i (x.val j (i+1)))
  rw [map_smul, map_smul, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one,
    pow_add, pow_add, smul_add, smul_smul, smul_smul,
    mul_left_comm ((-1 : R)^i) ((-1 : R)^(i*j)), transpose_sign_sq, mul_one, add_comm]

/-- The chain map obtained from the C.1 signed exchange in every degree. -/
private def transposeMap : K.total ⟶ K.flip.total :=
  ChainComplex.ofHom _ _ _ _ _ _ (fun n => ModuleCat.ofHom (K.transposeDiagonal n))
    (fun n => ModuleCat.hom_ext (DFunLike.ext _ _ (K.transposeDiagonal_d n)))

/-- The degreewise inverse law gives the chain map inverse used by `transpose`. -/
private theorem transposeMap_twice : K.transposeMap ≫ K.flip.transposeMap = 𝟙 K.total := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact DFunLike.ext _ _ (K.transposeDiagonal_transposeDiagonal n)

/-- The C.1 comparison between both orders of totalization for a first quadrant grid. -/
def transpose : K.total ≅ K.flip.total where
  hom := K.transposeMap
  inv := K.flip.transposeMap
  hom_inv_id := K.transposeMap_twice
  inv_hom_id := K.flip.transposeMap_twice

/-- The degree component of the C.1 comparison as a module morphism. -/
theorem transpose_hom_f (n : ℕ) :
    K.transpose.hom.f n = ModuleCat.ofHom (K.transposeDiagonal n) := rfl

/-- The C.1 chain isomorphism moves a coordinate to the opposite bidegree
with its Koszul sign. -/
theorem transpose_apply (n : ℕ) (x : K.diagonal n) (i j : ℕ) :
    (K.transpose.hom.f n x : K.flip.diagonal n).val i j =
      (-1 : R)^(i*j) • x.val j i := rfl

/-- The C.1 exchange for the flipped grid undoes the original chain map. -/
theorem transpose_transpose : K.transpose.hom ≫ K.flip.transpose.hom = 𝟙 K.total :=
  K.transpose.hom_inv_id

end SHIGURE.Transitivity.Grid
