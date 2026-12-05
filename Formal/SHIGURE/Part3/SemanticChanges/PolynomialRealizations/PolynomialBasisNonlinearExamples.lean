import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisModelIsomorphisms
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearChangeExamples
import Mathlib.Tactic.Ring

/-! # Nonlinear actual models under a nonidentity change of basis

The independent model has three sorts and a required Law. Negating every
basis conjugates its quadratic quantity and its parameter-dependent total
operation. The original all-sort zero state map remains noninvertible.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.PolynomialBasisNonlinearExamples

open CategoryTheory ActualModelExamples ConstrainedChanges.PolynomialNaturalMaps

/-- Negation is an invertible basis matrix on each of the three independent sorts. -/
def minusBasis : PolynomialBasisFamily ℤ (fun _ : signature.SortType => 1) :=
  fun _ => -1

/-- Every inverse basis in this example is the same negation. -/
theorem minusBasis_inv : minusBasis⁻¹ = minusBasis := by
  funext s
  change (-1 : Matrix.GeneralLinearGroup (Fin 1) ℤ)⁻¹ = -1
  simp only [inv_neg, inv_one]

/-- The actual native carrier map is negation on all coefficient algebras. -/
theorem minusBasis_apply (S : Type) [CommRing S] [Algebra ℤ S]
    (s : signature.SortType) (x : Fin 1 → S) (j : Fin 1) :
    minusBasis.natural.app S s x j = -x j := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simp [PolynomialBasisFamily.natural, PolynomialBasisFamily.matrices, minusBasis,
    StateMatrices.toNatural, NaturalLinearStateFamily.app, evaluateMatrix,
    Matrix.mulVec, dotProduct, Matrix.map_apply,
    Units.val_neg, Matrix.one_apply]
  exact fun h => False.elim (h (Subsingleton.elim _ _))

/-- This is a Lawful model produced by actual structure isomorphisms. -/
def changedModel : NaturalModel ℤ theory (fun _ => 1) := model.changeBasis minusBasis

/-- The original parameter-dependent primitive is conjugated with the right convention. -/
theorem changedModel_mix (S : Type) [CommRing S] [Algebra ℤ S] (x p : S) :
    ((changedModel.evaluate S).obj.total .mix
      (Assignment.cons (fun _ => x) (Assignment.cons (fun _ => p) Assignment.empty))) 0 =
      -x ^ 2 + p := by
  change ((natural.changeBasis minusBasis).toStructure S).total .mix _ 0 = _
  rw [NaturalStructure.changeBasis_total, minusBasis_inv, minusBasis_apply]
  change -(minusBasis.natural.app S .state (fun _ => x) 0 ^ 2 +
    minusBasis.natural.app S .parameter (fun _ => p) 0) = -x ^ 2 + p
  rw [minusBasis_apply, minusBasis_apply]
  ring

/-- The actual quantity has coefficient minus one after the same basis change. -/
theorem changedModel_quantity (S : Type) [CommRing S] [Algebra ℤ S] (x : S) :
    ((changedModel.evaluate S).obj.quantity ()
      (Assignment.cons (fun _ => x) Assignment.empty)) 0 = -x ^ 2 := by
  change ((natural.changeBasis minusBasis).toStructure S).quantity () _ 0 = _
  rw [NaturalStructure.changeBasis_quantity, minusBasis_inv, minusBasis_apply]
  change -(minusBasis.natural.app S .state (fun _ => x) 0 ^ 2) = -x ^ 2
  rw [minusBasis_apply]
  rw [neg_sq]

/-- Basis change does not preserve the literal independent model object. -/
theorem changedModel_ne_original : changedModel ≠ model := by
  intro h
  have hx := congrArg (fun A : NaturalModel ℤ theory (fun _ => 1) =>
    ((A.evaluate ℤ).obj.quantity ()
      (Assignment.cons (fun _ => (1 : ℤ)) Assignment.empty)) 0) h
  dsimp only at hx
  rw [changedModel_quantity] at hx
  change (-1 : ℤ) = 1 at hx
  exact (by decide : (-1 : ℤ) ≠ 1) hx

/-- The original zero state change preserves the independent nonlinear primitives. -/
def zeroChange : NaturalLinearPrimitiveChange (Interpretation.identity theory) model model :=
  ⟨LinearChangeExamples.zeroFamily, LinearChangeExamples.zeroFamily_preserves⟩

/-- Its actual component is still noninjective, and hence is not a basis isomorphism. -/
theorem zeroChange_not_injective :
    ¬ Function.Injective ((zeroChange.toModelHom ℤ).hom.onSort .state) := by
  intro h
  have e : (fun _ : Fin 1 => (0 : ℤ)) = (fun _ : Fin 1 => (1 : ℤ)) := h rfl
  exact (by decide : (0 : ℤ) ≠ 1) (congrFun e 0)

end SHIGURE.PolynomialRealizations.PolynomialBasisNonlinearExamples
