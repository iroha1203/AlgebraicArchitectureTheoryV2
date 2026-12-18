import Formal.SHIGURE.Part4.DeformationsObstructions.MultiBinary
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPointZero

/-! # The conormal representative of the mixed term in Setting 12.15

## Implementation notes

We first take the conormal map of the ambient lift with zero pair
correction. This produces an A-linear functional without choosing
generators of the relation ideal. Reading the functional on each
relation then identifies it with the polynomial coefficient and
preserves the specified class under the coefficient comparison.
-/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι] (u v : Tangent S)

/-- The functional B(u,v) on the actual conormal module, with
linearity inherited from the extension morphism of Theorem 12.2. -/
def binary : Functional S :=
  (binaryPoint S u v).representative S _ (binary_point S u v)

/-- This functional evaluates on each polynomial relation as its mixed
coefficient and hence vanishes on products of two relations. -/
theorem binary_apply (x : S.toExtension.ker) :
    read S (binary S u v) x = (terms (center S) x.val).b u.val v.val := by
  apply (pairTop k).faithful
  rw [binary,Based.read_representative,binary_value]

/-- Multiplication of a relation by a polynomial scales its mixed
term by the scalar value of that polynomial (Setting 12.15). -/
theorem binary_multiple (g f : MvPolynomial ι k) (hf : aeval S.val f = 0) :
    (terms (center S) (g * f)).b u.val v.val =
      aeval (center S) g * (terms (center S) f).b u.val v.val := by
  let x : S.toExtension.ker := ⟨f,by
    change f ∈ S.ker
    rw [S.ker_eq_ker_aeval_val]
    exact hf⟩
  have e := read_pair (center S) (g * f) u.val v.val
  rw [map_mul,read_pair,read_pair,pack₂_mul] at e
  have a : aeval (center S) f = 0 := center_zero S x
  have b : (terms (center S) f).d u.val = 0 := tangent_zero S u x
  have c : (terms (center S) f).d v.val = 0 := tangent_zero S v x
  rw [a,b,c] at e
  simpa only [mul_zero,add_zero] using (pack₂_eq.mp e.symm).2.2.2

/-- Products of relations and all their sums have zero mixed coefficient. -/
theorem binary_square (x : S.toExtension.ker) (h : x.val ∈ S.toExtension.ker ^ 2) :
    (terms (center S) x.val).b u.val v.val = 0 := by
  rw [← binary_apply S u v x]
  change binary S u v (Extension.Cotangent.mk x) = 0
  rw [(Extension.Cotangent.mk_eq_zero_iff x).mpr h,map_zero]

/-- The image in O is the specified class at the prescribed pair point. -/
theorem binary_class :
    classOf S (binary S u v) = (binaryPoint S u v).specified S :=
  Based.representative_class _ _ _ _

/-- Symmetry in the two directions is inherited from the polynomial forms. -/
theorem binary_swap : binary S u v = binary S v u := by
  apply read_ext
  intro x
  rw [binary_apply,binary_apply]
  exact (symmetric _ _).swap _ _

end SHIGURE.Mixed
