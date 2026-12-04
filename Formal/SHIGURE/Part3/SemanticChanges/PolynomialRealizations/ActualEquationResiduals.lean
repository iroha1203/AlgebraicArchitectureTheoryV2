import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualEquationBase
import Formal.SHIGURE.Part1.RingEquations

/-! # Coefficient equations for actual unconditional Laws

For a literal Part I equation, satisfaction on every coefficient algebra is
proved equivalent to vanishing of every coefficient of its extracted residual.
The generic polynomial algebra is among the quantified algebras. Applying this
criterion to an arbitrary small family constructs its actual natural models.

## Implementation notes

The coefficient locus is a subtype of unrestricted primitive coefficient data.
Its predicate is derived from the original evaluator, rather than accepting a
completed model certificate. Restricting the primitive polynomial equivalence
then identifies this locus with all natural models of the written theory.
-/

universe u

namespace SHIGURE.PolynomialRealizations

/-- The original ordered equation keeps the same context, terms and truth input. -/
def ActualPolynomialEquation.toOrderedEquation {sig : Signature.{u}}
    (E : ActualPolynomialEquation sig) : OrderedEquation sig :=
  ⟨E.context, E.result, .truth, E.left, E.right⟩

/-- Passage to the existing ordered-equation API preserves the exact Part I Law. -/
@[simp] theorem ActualPolynomialEquation.toOrderedEquation_toLaw {sig : Signature.{u}}
    (E : ActualPolynomialEquation sig) : E.toOrderedEquation.toLaw = E.toLaw := rfl

noncomputable section

open MvPolynomial

variable {R : Type u} [CommRing R] {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] {rank : sig.SortType → ℕ}

/-- The actual Law on each algebra compares the original total typed term values. -/
theorem ActualPolynomialEquation.holds_iff_totalValue (E : ActualPolynomialEquation sig)
    (A : NaturalStructure R sig rank) (S : Type u) [CommRing S] [Algebra R S] :
    E.toLaw.Holds (A.toStructure S) ↔
      ∀ xs : Assignment (fun s => Fin (rank s) → S) E.context,
        E.left.totalValue (A.toStructure S) xs = E.right.totalValue (A.toStructure S) xs :=
  Law.holds_equality_totalValue_iff E.left E.right (A.toStructure S)

/-- The generic input proves that all-algebra Law satisfaction is polynomial equality. -/
theorem ActualPolynomialEquation.holds_all_iff_polynomial_eq
    (E : ActualPolynomialEquation sig) (A : NaturalStructure R sig rank) :
    (∀ (S : Type u) [CommRing S] [Algebra R S], E.toLaw.Holds (A.toStructure S)) ↔
      ∀ j, A.termPolynomial E.left j = A.termPolynomial E.right j := by
  constructor
  · intro holds j
    let P := MvPolynomial (InputCoordinate rank E.context) R
    let xs := (assignmentCoordinatesEquiv rank P E.context).symm X
    exact congrFun ((E.holds_iff_totalValue A P).1 (holds P) xs) j
  · intro same S inst alg
    apply (E.holds_iff_totalValue A S).2
    intro xs
    funext j
    calc
      E.left.totalValue (A.toStructure S) xs j =
          aeval (assignmentCoordinatesEquiv rank S E.context xs)
            (A.termPolynomial E.left j) := (A.termPolynomial_aeval E.left S xs j).symm
      _ = aeval (assignmentCoordinatesEquiv rank S E.context xs)
            (A.termPolynomial E.right j) := congrArg _ (same j)
      _ = E.right.totalValue (A.toStructure S) xs j :=
        A.termPolynomial_aeval E.right S xs j

/-- The ordered residual vanishes exactly when every output polynomial agrees. -/
theorem ActualPolynomialEquation.residual_zero_iff_polynomial_eq
    (E : ActualPolynomialEquation sig) (A : NaturalStructure R sig rank) :
    (∀ j, E.residual A j = 0) ↔
      ∀ j, A.termPolynomial E.left j = A.termPolynomial E.right j := by
  constructor
  · intro zero j
    exact sub_eq_zero.mp (zero j)
  · intro same j
    exact sub_eq_zero.mpr (same j)

/-- Polynomial residual vanishing is equivalent to vanishing of all monomial coefficients. -/
theorem ActualPolynomialEquation.residual_zero_iff_coeff_zero
    (E : ActualPolynomialEquation sig) (A : NaturalStructure R sig rank) :
    (∀ j, E.residual A j = 0) ↔
      ∀ j m, coeff m (E.residual A j) = 0 := by
  constructor
  · intro zero j m
    rw [zero j, coeff_zero]
  · intro zero j
    apply MvPolynomial.ext
    intro m
    exact (zero j m).trans (coeff_zero m).symm

/-- Main all-algebra residual criterion for the actual unconditional Part I Law. -/
theorem ActualPolynomialEquation.holds_all_iff_residual_zero
    (E : ActualPolynomialEquation sig) (A : NaturalStructure R sig rank) :
    (∀ (S : Type u) [CommRing S] [Algebra R S], E.toLaw.Holds (A.toStructure S)) ↔
      ∀ j, E.residual A j = 0 :=
  (E.holds_all_iff_polynomial_eq A).trans (E.residual_zero_iff_polynomial_eq A).symm

/-- Main coefficient criterion, with every output and every input monomial retained. -/
theorem ActualPolynomialEquation.holds_all_iff_coeff_zero
    (E : ActualPolynomialEquation sig) (A : NaturalStructure R sig rank) :
    (∀ (S : Type u) [CommRing S] [Algebra R S], E.toLaw.Holds (A.toStructure S)) ↔
      ∀ j m, coeff m (E.residual A j) = 0 :=
  (E.holds_all_iff_residual_zero A).trans (E.residual_zero_iff_coeff_zero A)

/-- The existing ordered residual evaluates precisely the extracted polynomial residual. -/
theorem ActualPolynomialEquation.ordered_residual_apply
    (E : ActualPolynomialEquation sig) (A : NaturalStructure R sig rank)
    (S : Type u) [CommRing S] [Algebra R S]
    (xs : E.toOrderedEquation.jointInputs (A.toStructure S)) (j : Fin (rank E.result)) :
    letI : CommRing ((A.toStructure S).carrier E.toOrderedEquation.result) :=
      show CommRing (Fin (rank E.result) → S) from inferInstance
    E.toOrderedEquation.residual (A.toStructure S) xs j =
      aeval (assignmentCoordinatesEquiv rank S E.context xs.val) (E.residual A j) := by
  letI : CommRing ((A.toStructure S).carrier E.toOrderedEquation.result) :=
    show CommRing (Fin (rank E.result) → S) from inferInstance
  have left : E.toOrderedEquation.leftValue (A.toStructure S) xs =
      E.left.totalValue (A.toStructure S) xs.val :=
    Term.evaluates_unique _ E.left _
      ((E.left.mem_eval_iff _ _ _).1 (E.toOrderedEquation.leftValue_mem _ xs))
      (Term.evaluates_totalValue _ E.left _)
  have right : E.toOrderedEquation.rightValue (A.toStructure S) xs =
      E.right.totalValue (A.toStructure S) xs.val :=
    Term.evaluates_unique _ E.right _
      ((E.right.mem_eval_iff _ _ _).1 (E.toOrderedEquation.rightValue_mem _ xs))
      (Term.evaluates_totalValue _ E.right _)
  rw [OrderedEquation.residual_eq_sub, left, right]
  exact (E.residual_aeval A S xs.val j).symm

variable {I : Type u}

/-- Every required Law of an arbitrary small equation theory is tested coefficientwise. -/
theorem equationTheory_holds_all_iff_coeff_zero (E : I → ActualPolynomialEquation sig)
    (A : NaturalStructure R sig rank) :
    (∀ (S : Type u) [CommRing S] [Algebra R S], (equationTheory E).Holds (A.toStructure S)) ↔
      ∀ i j m, coeff m ((E i).residual A j) = 0 := by
  constructor
  · intro holds i
    exact ((E i).holds_all_iff_coeff_zero A).1 (fun S _ _ => holds S i)
  · intro zero S inst alg i
    exact ((E i).holds_all_iff_coeff_zero A).2 (zero i) S

/-- Construct an actual natural model from the primitive data's residual coefficients. -/
def naturalModelOfResidualCoefficients (E : I → ActualPolynomialEquation sig)
    (A : NaturalStructure R sig rank)
    (zero : ∀ i j m, coeff m ((E i).residual A j) = 0) :
    NaturalModel R (equationTheory E) rank :=
  ⟨A, (equationTheory_holds_all_iff_coeff_zero E A).2 zero⟩

/-- The coefficient presentation of every natural model of the literal equation theory. -/
def equationModelPolynomialEquiv (E : I → ActualPolynomialEquation sig) :
    {C : CoefficientStructure R sig rank //
      ∀ i j m, coeff m ((E i).residual C.toNatural j) = 0} ≃
        NaturalModel R (equationTheory E) rank where
  toFun C := naturalModelOfResidualCoefficients E C.val.toNatural C.property
  invFun A := ⟨A.val.coefficients, by
    rw [NaturalStructure.toNatural_coefficients]
    exact (equationTheory_holds_all_iff_coeff_zero E A.val).1 A.property⟩
  left_inv C := by
    apply Subtype.ext
    exact C.val.coefficients_toNatural
  right_inv A := by
    apply Subtype.ext
    exact A.val.toNatural_coefficients

/-- The polynomial-model correspondence uses exactly the evaluated primitive structure. -/
theorem equationModelPolynomialEquiv_val (E : I → ActualPolynomialEquation sig)
    (C : {C : CoefficientStructure R sig rank //
      ∀ i j m, coeff m ((E i).residual C.toNatural j) = 0}) :
    (equationModelPolynomialEquiv E C).val = C.val.toNatural := rfl

end

end SHIGURE.PolynomialRealizations
