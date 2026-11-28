import Formal.SHIGURE.Part2.StackQuantities.QuantityLaws
import Mathlib.Algebra.MvPolynomial.Rename

/-! # Scalar Law terms as polynomials in their quantity occurrences

Implementation notes: binary paths distinguish separate quantity occurrences,
including repeated uses of the same quantity. Negation preserves the paths.
Coefficients use the same composite scalar map as the independent Law semantics,
so no extra scalar-tower instance is needed. The polynomial is constructed from
the written syntax before any interpretation or clopen partition is supplied.
The lift of binary paths matches the universe of the existing clopen polynomial
API while preserving the same addresses under `ULift.down`.
-/

noncomputable section

namespace SHIGURE.StackQuantities.ScalarLawTerm

universe u

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {S J : Type u} {σ : PrimitiveLinearSignature S J}
  {τ : PrimitiveSetSignature J} {Q : QuantitySignature k S J σ}
  {V : LawInputs S J}

/-- Translate written scalar syntax into the polynomial ring whose variables
are paths to quantity occurrences; this is an API for structural Law transport. -/
def toPolynomial (e : ScalarLawTerm τ V Q) (A : Type u)
    [CommRing A] [Algebra R A] : MvPolynomial (ULift.{u} (List Bool)) A :=
  match e with
  | .scalar a => MvPolynomial.C (algebraMap R A (algebraMap k R a))
  | .quantity _ _ => MvPolynomial.X ⟨[]⟩
  | .add e f => MvPolynomial.rename (fun p : ULift.{u} (List Bool) => ⟨false :: p.down⟩) (e.toPolynomial A) +
      MvPolynomial.rename (fun p : ULift.{u} (List Bool) => ⟨true :: p.down⟩) (f.toPolynomial A)
  | .mul e f => MvPolynomial.rename (fun p : ULift.{u} (List Bool) => ⟨false :: p.down⟩) (e.toPolynomial A) *
      MvPolynomial.rename (fun p : ULift.{u} (List Bool) => ⟨true :: p.down⟩) (f.toPolynomial A)
  | .neg e => -e.toPolynomial A

variable {C : AffineCarriers R S J}

/-- Interpret a path by the actual quantity occurrence at that address.
Unused paths have value zero; no Law satisfaction premise enters this map. -/
def leafEvaluation (e : ScalarLawTerm τ V Q)
    (ops : PrimitiveLinearInterpretation C σ) (setOps : PrimitiveSetInterpretation C τ)
    (A : Type u) [CommRing A] [Algebra R A]
    (q : QuantityCandidate ops Q A) (v : ActualLawInput C V A) : ULift.{u} (List Bool) → A :=
  match e with
  | .scalar _ => fun _ => 0
  | .quantity i arg => fun path => match path.down with
      | [] => extendedQuantity ops Q A q i (arg.eval ops setOps A v)
      | _ :: _ => 0
  | .add e f | .mul e f => fun path => match path.down with
      | [] => 0
      | false :: rest => e.leafEvaluation ops setOps A q v ⟨rest⟩
      | true :: rest => f.leafEvaluation ops setOps A q v ⟨rest⟩
  | .neg e => e.leafEvaluation ops setOps A q v

/-- Polynomial evaluation recovers the independent typed scalar semantics
for every coefficient algebra, interpretation, candidate and actual input. -/
theorem eval_toPolynomial (e : ScalarLawTerm τ V Q)
    (ops : PrimitiveLinearInterpretation C σ) (setOps : PrimitiveSetInterpretation C τ)
    (A : Type u) [CommRing A] [Algebra R A]
    (q : QuantityCandidate ops Q A) (v : ActualLawInput C V A) :
    MvPolynomial.eval (e.leafEvaluation ops setOps A q v) (e.toPolynomial (R := R) A) =
      e.eval ops setOps Q A q v := by
  induction e with
  | scalar a => simp only [toPolynomial, MvPolynomial.eval_C, eval]
  | quantity i arg => simp only [toPolynomial, MvPolynomial.eval_X, leafEvaluation, eval]
  | add e f he hf =>
      simpa only [toPolynomial, MvPolynomial.eval_add, MvPolynomial.eval_rename,
        leafEvaluation, Function.comp_def, eval] using congrArg₂ (· + ·) he hf
  | mul e f he hf =>
      simpa only [toPolynomial, MvPolynomial.eval_mul, MvPolynomial.eval_rename,
        leafEvaluation, Function.comp_def, eval] using congrArg₂ (· * ·) he hf
  | neg e he =>
      simpa only [toPolynomial, MvPolynomial.eval_neg, leafEvaluation, eval] using
        congrArg Neg.neg he

open scoped BigOperators

/-- Interpolation of actual quantity applications supplies interpolation of
every occurrence address. Structural transport discharges the quantity premise
using its primitive-map comparisons before applying scalar polynomial patching. -/
theorem leafEvaluation_eq_sum_of_quantity {D : AffineCarriers R S J}
    (e : ScalarLawTerm τ V Q)
    (ops : PrimitiveLinearInterpretation C σ) (setOps : PrimitiveSetInterpretation C τ)
    (ops' : PrimitiveLinearInterpretation D σ) (setOps' : PrimitiveSetInterpretation D τ)
    (A : Type u) [CommRing A] [Algebra R A]
    (q : QuantityCandidate ops Q A) (v : ActualLawInput C V A)
    {ι : Type u} [Fintype ι] (w : ι → A)
    (q' : ι → QuantityCandidate ops' Q A) (v' : ι → ActualLawInput D V A)
    (hquantity : ∀ i (arg : ModuleInputTerm (σ := σ) (k := k) τ V (Q.type i).generators),
      extendedQuantity ops Q A q i (arg.eval ops setOps A v) =
        ∑ c, w c * extendedQuantity ops' Q A (q' c) i (arg.eval ops' setOps' A (v' c))) :
    ∀ a, e.leafEvaluation ops setOps A q v a =
      ∑ i, w i * e.leafEvaluation ops' setOps' A (q' i) (v' i) a := by
  induction e with
  | scalar a => intro path; simp only [leafEvaluation, mul_zero, Finset.sum_const_zero]
  | quantity i arg =>
      rintro ⟨path⟩
      cases path with
      | nil => exact hquantity i arg
      | cons b rest => simp only [leafEvaluation, mul_zero, Finset.sum_const_zero]
  | add e f he hf | mul e f he hf =>
      rintro ⟨path⟩
      cases path with
      | nil => simp only [leafEvaluation, mul_zero, Finset.sum_const_zero]
      | cons b rest =>
          cases b with
          | false => exact he ⟨rest⟩
          | true => exact hf ⟨rest⟩
  | neg e he => exact he

/-- A common clopen interpolation of the actual quantity leaves interpolates
the original typed scalar Law term. The leaf equation is the primitive-value
comparison supplied by structural transport, rather than a Law premise. -/
theorem eval_eq_sum_of_leafEvaluation {D : AffineCarriers R S J}
    (e : ScalarLawTerm τ V Q)
    (ops : PrimitiveLinearInterpretation C σ) (setOps : PrimitiveSetInterpretation C τ)
    (ops' : PrimitiveLinearInterpretation D σ) (setOps' : PrimitiveSetInterpretation D τ)
    (A : Type u) [CommRing A] [Algebra R A]
    (q : QuantityCandidate ops Q A) (v : ActualLawInput C V A)
    {ι : Type u} [Fintype ι] (w : ι → A) (hw : CompleteOrthogonalIdempotents w)
    (q' : ι → QuantityCandidate ops' Q A) (v' : ι → ActualLawInput D V A)
    (hleaf : ∀ a, e.leafEvaluation ops setOps A q v a =
      ∑ i, w i * e.leafEvaluation ops' setOps' A (q' i) (v' i) a) :
    e.eval ops setOps Q A q v = ∑ i, w i * e.eval ops' setOps' Q A (q' i) (v' i) := by
  rw [← e.eval_toPolynomial ops setOps A q v]
  rw [show e.leafEvaluation ops setOps A q v =
    fun a => ∑ i, w i * e.leafEvaluation ops' setOps' A (q' i) (v' i) a from funext hleaf]
  rw [clopen_polynomial_residual w hw]
  simp_rw [eval_toPolynomial]

end SHIGURE.StackQuantities.ScalarLawTerm
