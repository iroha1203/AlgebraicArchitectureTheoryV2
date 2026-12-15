import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedExact
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentExamples

/-!
# The quotient in degree one is necessary (C.1)

For the resolution of the integers, a relation given by a variable
indexed by zero survives in the conormal module. Its square dies, even
though a normalized one-form lifting the square is nonzero.
-/

namespace SHIGURE.Cotangent
open CategoryTheory Simplicial PolynomialResolution

universe u

/-- On a name the two faces are the label and the name of its evaluation. -/
private theorem value_on_name {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)
    (x : stage A 1) :
    ((face A (0 : Fin 2)).subToKer (face A (1 : Fin 2)) (name A 1 x)).val =
      x - name A 0 (pull A (empty 1) x) := by
  exact congrArg₂ (· - ·)
    ((DFunLike.congr_fun (first_face A 0) (name A 1 x)).trans (evaluate_name A 1 x))
    (second_face A x)

/-- The class of the corrected name of a squared relation is zero. -/
private theorem difference_square {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)
    (x : stage A 1) (hx : pull A (empty 1) x = 0) :
    difference A (form A 1 (name A 1 (x ^ 2)) - form A 1 (name A 1 0)) = 0 := by
  rw [map_sub, difference_form, difference_form, ← map_sub,
    Algebra.Extension.Cotangent.mk_eq_zero_iff, Submodule.coe_sub, value_on_name,
    value_on_name, map_pow, hx, zero_pow (by decide), map_zero, sub_sub_sub_cancel_right, sub_zero]
  exact Ideal.pow_mem_pow (show x ∈ (presentation A 0).ker from hx) 2

/-- The normalized form in the integer example gives a nonzero relation. -/
theorem integer_relation_ne :
    let A := CommAlgCat.of ℤ ℤ
    ∃ b : (full A).X 1, toRelation A b ≠ 0 := by
  intro A
  obtain ⟨_, b, _, hb, hn⟩ := integer_normalization
  refine ⟨b, fun h => hn ?_⟩
  rw [← hb, ← toRelation_d, h, map_zero]

/-- The differential of the lift of the square of the zero-indexed
variable is nonzero on normalized chains but dies in the quotient. -/
theorem integer_relation_kernel :
    let A := CommAlgCat.of ℤ ℤ
    ∃ b : (full A).X 1, b ≠ 0 ∧ toRelation A b = 0 := by
  intro A
  letI : Nontrivial A := inferInstanceAs (Nontrivial ℤ)
  let x := name A 0 0
  have hx : pull A (empty 1) x = 0 := by
    unfold x
    rw [augmentation_eval, evaluate_name]
  have hsq : x ^ 2 ≠ 0 := by
    letI : IsDomain (stage A 1) := inferInstanceAs (IsDomain (MvPolynomial (stage A 0) ℤ))
    exact pow_ne_zero 2 (name_zero_ne A 0)
  let y := form A 1 (name A 1 (x ^ 2)) - form A 1 (name A 1 0)
  have hy : (forms A).δ (1 : Fin 2) y = 0 := by
    unfold y
    rw [map_sub, second_form, second_form, map_pow, hx, zero_pow (by decide), map_zero, sub_self]
  obtain ⟨b, hb⟩ := (incl_range (forms A) 0 y).mpr (fun i => by
    change Fin 1 at i
    rw [Subsingleton.elim i 0]
    exact hy)
  refine ⟨b, ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at hb
    apply hsq
    apply (generators A 1).cotangentSpaceBasis.injective
    rw [basis_eq, basis_eq]
    exact sub_eq_zero.mp hb.symm
  · change difference A (incl (forms A) 1 b) = 0
    rw [hb]
    exact difference_square A x hx

end SHIGURE.Cotangent
