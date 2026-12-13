import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisComparisons
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisNonlinearExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPrimitiveBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryEmptyExamples

/-! # A singular actual state change and its independent basis comparisons

The original three-sort nonlinear Lawful model supplies both independent
endpoints. Its zero state change is singular on the integer carrier. Empty
fixed data permits this change, and the acting bases remain invertible.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.MovingBasisSingularExamples

open CategoryTheory ActualModelExamples BoundedPrimitiveBasicExamples
  PolynomialBasisNonlinearExamples SemanticChanges.ClosedFixedTheoryEmptyExamples

/-- The shared signature has no relations, allowing the empty natural datum for the singular example
of Proposition 7.9(2). -/
local instance : IsEmpty emptySignature.Rel := inferInstanceAs (IsEmpty PEmpty)
/-- No partial names occur in the fixed signature, so the singular example of Proposition 7.9(2)
needs no shared domain data. -/
local instance : IsEmpty emptySignature.Partial := inferInstanceAs (IsEmpty PEmpty)

/-- The natural model on the already existing empty fixed vocabulary. -/
def emptyNatural : NaturalStructure ℤ emptySignature (fun _ => 0) where
  total f := PEmpty.elim f
  quantity q := PEmpty.elim q

/-- Over any integer algebra, emptiness of every shared declaration identifies the singular
example's reduct with the empty datum in Proposition 7.9(2). -/
private theorem emptyNatural_structure (S : Type) [CommRing S] [Algebra ℤ S] :
    emptyNatural.toStructure S = emptyData := by
  refine Structure.ext ?_ ?_ ?_ ?_ ?_ ?_
  · funext s
    exact PEmpty.elim s
  all_goals exact Function.hfunext (by rfl) (fun x _ _ => PEmpty.elim x)

/-- The original closed empty inclusions and ranks define the actual independent fixed data. -/
def emptyFixedData : MovingFixedData ℤ (Interpretation.identity theory)
    (fun _ => 1) (fun _ => 1) emptySignature (fun _ => 0) where
  sourceNames := emptyNames signature
  targetNames := emptyNames signature
  data := emptyNatural
  sourceRanks s := PEmpty.elim s
  targetRanks s := PEmpty.elim s
  sharedSorts s := PEmpty.elim s

/-- The original nonlinear models and their independently supplied singular arrow. -/
def zeroPoint : MovingSemanticPoint validEquations validEquations
    quadraticBounds quadraticBounds emptyFixedData where
  source := model
  target := model
  sourceBound := natural_hasQuadraticBounds
  targetBound := natural_hasQuadraticBounds
  change := ⟨zeroChange, by
    rintro S inst alg s ⟨t, ht⟩
    exact PEmpty.elim t⟩
  sourceFixed S _ _ := (empty_reduct (model.evaluate S).obj).trans (emptyNatural_structure S).symm
  targetFixed S _ _ := (empty_reduct (model.evaluate S).obj).trans (emptyNatural_structure S).symm

/-- Both independent bases are minus one; all empty fixed-sort obligations are generated. -/
def minusPair : MovingBasisGroup emptyFixedData :=
  ⟨⟨minusBasis, minusBasis⟩, ⟨fun s => PEmpty.elim s, fun s => PEmpty.elim s⟩⟩

/-- The whole point is changed by the actual right action. -/
def changedPoint := zeroPoint.changeBasis minusPair

/-- The changed point retains the advertised conjugated nonlinear source operation. -/
theorem changedPoint_mix (S : Type) [CommRing S] [Algebra ℤ S] (x p : S) :
    ((changedPoint.source.evaluate S).obj.total .mix
      (Assignment.cons (fun _ => x) (Assignment.cons (fun _ => p) Assignment.empty))) 0 =
      -x ^ 2 + p :=
  changedModel_mix S x p

/-- The same whole point retains its Lawful conjugated quantity. -/
theorem changedPoint_quantity (S : Type) [CommRing S] [Algebra ℤ S] (x : S) :
    ((changedPoint.source.evaluate S).obj.quantity ()
      (Assignment.cons (fun _ => x) Assignment.empty)) 0 = -x ^ 2 :=
  changedModel_quantity S x

/-- The actual new state map is zero at every coefficient algebra and every native input. -/
theorem changedPoint_change_apply (S : Type) [CommRing S] [Algebra ℤ S]
    (s : signature.SortType) (x : Fin 1 → S) (j : Fin 1) :
    changedPoint.change.val.val.app S s x j = 0 := by
  change minusBasis⁻¹.natural.app S s
    (LinearChangeExamples.zeroFamily.app S s (minusBasis.natural.app S s x)) j = 0
  rw [minusBasis_inv, minusBasis_apply, LinearChangeExamples.zeroFamily_apply, neg_zero]

/-- Singular state changes are retained by the whole-point action. -/
theorem changedPoint_change_not_injective :
    ¬ Function.Injective (changedPoint.change.val.val.app ℤ .state) := by
  intro h
  have e : (fun _ : Fin 1 => (0 : ℤ)) = (fun _ : Fin 1 => (1 : ℤ)) :=
    h (funext fun j => (changedPoint_change_apply ℤ .state _ j).trans
      (changedPoint_change_apply ℤ .state _ j).symm)
  exact (by decide : (0 : ℤ) ≠ 1) (congrFun e 0)

/-- The generated comparison has independent natural linear endpoint inverses. -/
def actualComparison : NaturalLinearComparison zeroPoint changedPoint :=
  NaturalLinearComparison.ofBasis zeroPoint minusPair

/-- Evaluation connects the same original state changes to the existing primitive comparison. -/
def actualPrimitiveComparison (S : Type) [CommRing S] [Algebra ℤ S] :=
  actualComparison.primitiveComparison S

/-- The full comparison reaches the existing actual comma category. -/
def actualCommaIso (S : Type) [CommRing S] [Algebra ℤ S] := actualComparison.commaIso S

/-- Negation is not an original-model automorphism: its quantity equation fails at one. -/
theorem no_negation_original_modelIso :
    ¬ ∃ a : NaturalLinearModelIso model model,
      ∀ (x : Fin 1 → ℤ) (j : Fin 1), a.hom.app ℤ .state x j = -x j := by
  rintro ⟨a, h⟩
  have hx := congrFun (a.quantity_comm ℤ ()
    (Assignment.cons (fun _ => (1 : ℤ)) Assignment.empty)) 0
  change a.hom.app ℤ .state (fun _ => (1 : ℤ) ^ 2) 0 =
    (a.hom.app ℤ .state (fun _ => 1) 0) ^ 2 at hx
  rw [h, h] at hx
  exact (by decide : (-1 : ℤ) ≠ 1) hx

/-- Identity fixes the original nonempty closed parameter/value vocabulary. -/
theorem identity_fixes_nonempty_shared :
    (1 : PolynomialBasisFamily ℤ (fun _ : signature.SortType => 1) ×
      PolynomialBasisFamily ℤ (fun _ : signature.SortType => 1)) ∈
        movingBasisSubgroup MovingPrimitiveBasicExamples.fixedData :=
  (movingBasisSubgroup MovingPrimitiveBasicExamples.fixedData).one_mem

/-- The same nonidentity bases are excluded when the original parameter sort is fixed. -/
theorem minusPair_not_fixes_nonempty_shared :
    (minusBasis, minusBasis) ∉ movingBasisSubgroup MovingPrimitiveBasicExamples.fixedData := by
  intro h
  have hs := congrArg
    (fun G : Matrix.GeneralLinearGroup (Fin 1) ℤ =>
      (show Matrix (Fin 1) (Fin 1) ℤ from G) 0 0) (h.1 false)
  change (-1 : ℤ) = 1 at hs
  exact (by decide : (-1 : ℤ) ≠ 1) hs

end SHIGURE.PolynomialRealizations.MovingBasisSingularExamples
