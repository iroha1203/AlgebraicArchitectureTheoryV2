import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTheory
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafExample

/-! # Changing just the Law on a single fixed polynomial vocabulary -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticTheoryExample

open CategoryTheory AlgebraicGeometry ActualModelExamples ArithmeticSheafExample
  SheafPolynomialBasicExamples ArithmeticTheory

/-- The vocabulary is unchanged when the coefficient of the Law varies. -/
def specified (n : ℤ) : ArithmeticTheory ℤ where
  theory := ⟨ActualModelExamples.theory, inferInstance, inferInstance⟩
  index := Unit
  law _ := ⟨[.state], .state, law n⟩

/-- The original quadratic model, forgetting its degree labels. -/
def affine : NaturalModels ℤ (specified 2).theory.obj := ⟨fun _ => 1, model⟩

/-- The same quadratic model distinguishes the two families on the generic test. -/
theorem free_test :
    (specified 2).free (RingHom.id ℤ) affine ∧
    ¬ (specified 1).free (RingHom.id ℤ) affine := by
  constructor
  · intro _ S _ _ x
    funext j
    change x .here j + x .here j = algebraMap ℤ S 2 * x .here j
    rw [map_ofNat, two_mul]
  · intro h
    have e := congrFun (h () ℤ ⟨fun _ _ => 1⟩) (0 : Fin 1)
    change (1 : ℤ) + 1 = algebraMap ℤ ℤ 1 * 1 at e
    norm_num at e

/-- The existing locally free model is independent of the scalar constraint. -/
def localObject : LocallyFreePolynomialModels base (specified 2).theory.obj :=
  LocallyFreePolynomialModels.ofBounded (zeroModel base)

/-- On the same sheaf model the two Laws are separated by the unit section. -/
theorem local_test :
    (specified 2).localModels (X := base) (Int.castRingHom _) localObject ∧
    ¬ (specified 1).localModels (X := base) (Int.castRingHom _) localObject :=
  ⟨fun _ => positive, fun h => negative (h ())⟩

/-- The underlying identity need not induce a theory arrow when only the Law changes. -/
theorem identity_test :
    Permitted (S := specified 2) (T := specified 2) (𝟙 (specified 2).theory) ∧
    ¬ Permitted (S := specified 1) (T := specified 2) (𝟙 (specified 2).theory) := by
  refine ⟨permitted_id _, fun h => free_test.2 ?_⟩
  have e := h.1 ℤ (RingHom.id ℤ) affine free_test.1
  change (specified 1).free (RingHom.id ℤ)
    ((PolynomialTheory.modelPullback (R := ℤ) (𝟙 (specified 2).theory)).obj affine) at e
  rw [PolynomialTheory.modelPullback_id (specified 2).theory] at e
  exact e

/-- The original free object is an input to the full-subcategory construction. -/
def allowed : ((specified 2).free (RingHom.id ℤ)).FullSubcategory :=
  ⟨affine, free_test.1⟩

end SHIGURE.PolynomialRealizations.ArithmeticTheoryExample
