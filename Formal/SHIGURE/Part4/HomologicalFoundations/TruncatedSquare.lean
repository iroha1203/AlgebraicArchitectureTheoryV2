import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedFace
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialExtra
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialCycles

/-!
# Lifting the square of the relation ideal (Appendix C.1)

Lift each factor of a product of relations to a normalized polynomial.
Both lifts have augmentation zero, so the product represents zero in the
conormal module of the next presentation. Its differential over A vanishes.
-/

noncomputable section
namespace SHIGURE.Cotangent
open PolynomialResolution
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- Exactness of the augmented resolution in C.1 supplies the normalized
polynomial lift used for each factor in the square of the relation ideal. -/
private theorem lift_relation (r : stage A 1) (hr : r ∈ (presentation A 0).ker) :
    ∃ y : stage A 2, polyFace A (0 : Fin 2) y = r ∧ polyFace A (1 : Fin 2) y = 0 :=
  (augmentation_eq_zero_iff (modules A) (extra A) r).mp hr

/-- The second face in C.1 is over A, so normalization places each lift
in the kernel of the next presentation. -/
private theorem mem_ker_of_second_face (y : stage A 2)
    (hy : polyFace A (1 : Fin 2) y = 0) : y ∈ (presentation A 1).ker := by
  change pull A (empty 2) y = 0
  have h : pull A (empty 1) (polyFace A (1 : Fin 2) y) = pull A (empty 2) y :=
    DFunLike.congr_fun (pull_empty A (SimplexCategory.δ (1 : Fin 2)).toOrderHom) y
  rw [← h, hy, map_zero]

/-- For the comparison in C.1, products and sums of normalized lifts
give a lift inside the square of the next augmentation ideal. -/
private theorem lift_square (x : (presentation A 0).Ring)
    (hx : x ∈ (presentation A 0).ker ^ 2) :
    ∃ y : stage A 2, polyFace A (0 : Fin 2) y = x ∧ polyFace A (1 : Fin 2) y = 0 ∧
      y ∈ (presentation A 1).ker ^ 2 := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro r hr s hs
    obtain ⟨u, hu, hu'⟩ := lift_relation A r hr
    obtain ⟨v, hv, hv'⟩ := lift_relation A s hs
    refine ⟨u * v, ?_, ?_, ?_⟩
    · rw [map_mul, hu, hv]
    · rw [map_mul, hu', zero_mul]
    · rw [pow_two]
      exact Ideal.mul_mem_mul (mem_ker_of_second_face A u hu') (mem_ker_of_second_face A v hv')
  · rintro _ _ ⟨u, hu, hu', huI⟩ ⟨v, hv, hv', hvI⟩
    refine ⟨u + v, ?_, ?_, add_mem huI hvI⟩
    · rw [map_add, hu, hv]
    · rw [map_add, hu', hv', add_zero]

/-- In the comparison of C.1, changing a relation by an element of its
ideal square can be lifted without changing the base-changed one-form. -/
theorem square_preimage (x : stage A 1) (hx : x ∈ (presentation A 0).ker ^ 2) :
    ∃ y : stage A 2, polyFace A (0 : Fin 2) y = x ∧ polyFace A (1 : Fin 2) y = 0 ∧
      form A 1 y = 0 := by
  obtain ⟨y, hy, hy', hyI⟩ := lift_square A x hx
  refine ⟨y, hy, hy', ?_⟩
  let z : (presentation A 1).ker := ⟨y, mem_ker_of_second_face A y hy'⟩
  have hz := (Algebra.Extension.Cotangent.mk_eq_zero_iff z).mpr hyI
  exact ((presentation A 1).cotangentComplex_mk z).symm.trans
    ((congrArg (presentation A 1).cotangentComplex hz).trans (map_zero _))

end SHIGURE.Cotangent
