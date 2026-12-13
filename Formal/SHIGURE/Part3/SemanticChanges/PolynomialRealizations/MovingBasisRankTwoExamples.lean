import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisSingularExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisMatrixExamples

/-! # Rank-two bases acting on actual independent models and comparisons

The existing one-sort vocabulary has no operations. Thus every independently
chosen linear state matrix preserves its actual models; the noncommutative
basis order and the comparison square are tested on genuine moving points.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.MovingBasisRankTwoExamples

open CategoryTheory PolynomialBasisMatrixExamples
  SemanticChanges.ClosedFixedTheoryEmptyExamples

/-- The existing one-sort vocabulary is reused without new primitive declarations. -/
abbrev rankTwoSignature := NameOnlyFullExamples.emptyCarrierSignature
/-- The one-sort signature has no relation names, so the rank-two model in Proposition 7.9(2) needs
no relation data. -/
local instance : IsEmpty rankTwoSignature.Rel := inferInstanceAs (IsEmpty PEmpty)
/-- The one-sort signature has no partial names, so the rank-two model needs no domain data in
Proposition 7.9(2). -/
local instance : IsEmpty rankTwoSignature.Partial := inferInstanceAs (IsEmpty PEmpty)
/-- The empty shared signature contributes no relations to the fixed data of the rank-two example in
Proposition 7.9(2). -/
local instance : IsEmpty emptySignature.Rel := inferInstanceAs (IsEmpty PEmpty)
/-- The empty shared signature contributes no domain constraints to the rank-two basis comparison in
Proposition 7.9(2). -/
local instance : IsEmpty emptySignature.Partial := inferInstanceAs (IsEmpty PEmpty)

/-- Reuse the original one-sort empty vocabulary, with no imposed equations. -/
def equations : PEmpty → ActualPolynomialEquation rankTwoSignature := PEmpty.elim
/-- The rank-two family is an actual lawful natural model. -/
def model : NaturalModel ℤ (equationTheory equations) (fun _ => 2) :=
  ⟨⟨(fun f => PEmpty.elim f), (fun q => PEmpty.elim q)⟩, fun _ _ _ l => PEmpty.elim l⟩
/-- No primitive degree obligations occur in the existing empty vocabulary. -/
def bounds : PrimitiveDegreeBounds rankTwoSignature := ⟨PEmpty.elim, PEmpty.elim⟩
/-- Both endpoints have the existing empty closed reduct. -/
def fixedData : MovingFixedData ℤ (Interpretation.identity (equationTheory equations))
    (fun _ => 2) (fun _ => 2) emptySignature (fun _ => 0) where
  sourceNames := emptyNames rankTwoSignature
  targetNames := emptyNames rankTwoSignature
  data := MovingBasisSingularExamples.emptyNatural
  sourceRanks := fun s => PEmpty.elim s
  targetRanks := fun s => PEmpty.elim s
  sharedSorts := fun s => PEmpty.elim s

/-- With no shared declarations, both rank-two endpoints have the required reduct over every integer
algebra in Proposition 7.9(2). -/
private theorem fixed_reduct (U : Type) [CommRing U] [Algebra ℤ U] :
    (emptyNames rankTwoSignature).val.restrict (model.evaluate U).obj = fixedData.data.toStructure U := by
  refine Structure.ext ?_ ?_ ?_ ?_ ?_ ?_
  · funext s; exact PEmpty.elim s
  all_goals exact Function.hfunext (by rfl) (fun x _ _ => PEmpty.elim x)

/-- A constant all-sort basis on the existing one-sort carrier. -/
def family (H : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    PolynomialBasisFamily ℤ (fun _ : rankTwoSignature.SortType => 2) := fun _ => H

/-- An independently supplied state basis gives a whole actual point, including identity H. -/
def point (H : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    MovingSemanticPoint equations equations bounds bounds fixedData where
  source := model
  target := model
  sourceBound := ⟨fun f => PEmpty.elim f, fun q => PEmpty.elim q⟩
  targetBound := ⟨fun f => PEmpty.elim f, fun q => PEmpty.elim q⟩
  change := ⟨⟨PolynomialBasisFamily.natural (family H),
    fun _ _ _ => ⟨(fun f => PEmpty.elim f), (fun r => PEmpty.elim r),
      (fun p => PEmpty.elim p), (fun p => PEmpty.elim p), (fun q => PEmpty.elim q)⟩⟩,
      by rintro U inst alg s ⟨t, ht⟩; exact PEmpty.elim t⟩
  sourceFixed := fixed_reduct
  targetFixed := fixed_reduct

/-- The original whole point reads the independently chosen matrix on the actual carrier. -/
@[simp] theorem point_matrices (H : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    (point H).change.val.val.matrices () = (H : Matrix (Fin 2) (Fin 2) ℤ) :=
  congrFun (PolynomialBasisFamily.natural_matrices (family H)) ()

/-- Both bases are actual group elements fixing the existing empty closed data. -/
def bases (G F : Matrix.GeneralLinearGroup (Fin 2) ℤ) : MovingBasisGroup fixedData :=
  ⟨⟨fun _ => G, fun _ => F⟩, ⟨(fun s => PEmpty.elim s), (fun s => PEmpty.elim s)⟩⟩

/-- The identity state map is the original actual Part I identity on every test algebra. -/
theorem identity_change_apply (U : Type) [CommRing U] [Algebra ℤ U] (x : Fin 2 → U) :
    ((point 1).change.val.toModelHom U).hom.onSort () x = x := by
  change (PolynomialBasisFamily.natural (family 1)).app U () x = x
  have hf : family (1 : Matrix.GeneralLinearGroup (Fin 2) ℤ) = 1 := rfl
  rw [hf, PolynomialBasisFamily.natural_one]
  rfl

/-- The whole semantic right action multiplies noncommuting source bases in order. -/
theorem actual_right_action_order :
    (((point 1).changeBasis (bases upper 1)).changeBasis (bases lower 1)).change.val.val.matrices () =
      !![2, 1; 1, 1] := by
  rw [MovingSemanticPoint.changeBasis_mul, MovingSemanticPoint.changeBasis_matrix,
    point_matrices]
  change (↑((1 * 1 : Matrix.GeneralLinearGroup (Fin 2) ℤ)⁻¹) : Matrix (Fin 2) (Fin 2) ℤ) * 1 *
    (upper * lower : Matrix.GeneralLinearGroup (Fin 2) ℤ) = _
  simpa only [one_mul, inv_one, Units.val_one] using upper_lower_product

/-- Reversing the bases changes the original whole semantic point. -/
theorem actual_reverse_order_ne :
    ((point 1).changeBasis (bases upper 1)).changeBasis (bases lower 1) ≠
      ((point 1).changeBasis (bases lower 1)).changeBasis (bases upper 1) := by
  intro h
  have hm := congrArg (fun p : MovingSemanticPoint equations equations bounds bounds fixedData => p.change.val.val.matrices ()) h
  dsimp only at hm
  rw [MovingSemanticPoint.changeBasis_mul, MovingSemanticPoint.changeBasis_matrix,
    MovingSemanticPoint.changeBasis_mul, MovingSemanticPoint.changeBasis_matrix] at hm
  have hi : (point 1).change.val.val.matrices () = (1 : Matrix (Fin 2) (Fin 2) ℤ) := point_matrices 1
  change (↑((1 * 1 : Matrix.GeneralLinearGroup (Fin 2) ℤ)⁻¹) : Matrix (Fin 2) (Fin 2) ℤ) *
      (point 1).change.val.val.matrices () * (upper * lower : Matrix.GeneralLinearGroup (Fin 2) ℤ) =
    (↑((1 * 1 : Matrix.GeneralLinearGroup (Fin 2) ℤ)⁻¹) : Matrix (Fin 2) (Fin 2) ℤ) *
      (point 1).change.val.val.matrices () * (lower * upper : Matrix.GeneralLinearGroup (Fin 2) ℤ) at hm
  rw [hi] at hm
  simp only [one_mul, inv_one, Units.val_one] at hm
  exact bases_do_not_commute (Units.ext hm)

/-- The correct transformed actual point has the full original native comparison square. -/
def correctComparison := NaturalLinearComparison.ofBasis (point 1) (bases upper lower)

/-- Its comparison is a genuine Part I primitive comparison on every algebra. -/
def correctPrimitiveComparison (U : Type) [CommRing U] [Algebra ℤ U] :=
  correctComparison.primitiveComparison U

/-- The actual changed state arrow satisfies the square with inverse endpoint bases. -/
theorem correct_actual_square (U : Type) [CommRing U] [Algebra ℤ U] (x : Fin 2 → U) :
    ((point 1).changeBasis (bases upper lower)).change.val.val.app U ()
      ((PolynomialBasisFamily.natural ((family upper)⁻¹)).app U () x) =
    (PolynomialBasisFamily.natural ((family lower)⁻¹)).app U ()
      ((point 1).change.val.val.app U () x) := correctComparison.comm U () x

/-- Proposition 7.9(2) rank-two test. The upper source and lower target bases specialize the right
action formula to the expected inverse on the left. -/
theorem correct_change_matrix :
    ((point 1).changeBasis (bases upper lower)).change.val.val.matrices () = correctChange := by
  rw [MovingSemanticPoint.changeBasis_matrix, point_matrices]
  rfl

/-- The wrong formula is still a lawful actual state change, but fails the specified
endpoint square at the original native vector e₀ and output coordinate one. -/
theorem wrong_actual_square_at_e0 :
    (point (lower * upper)).change.val.val.app ℤ ()
      ((PolynomialBasisFamily.natural ((family upper)⁻¹)).app ℤ () ![1, 0]) 1 ≠
    (PolynomialBasisFamily.natural ((family lower)⁻¹)).app ℤ ()
      ((point 1).change.val.val.app ℤ () ![1, 0]) 1 := by
  change (PolynomialBasisFamily.natural (family (lower * upper))).app ℤ ()
    ((PolynomialBasisFamily.natural ((family upper)⁻¹)).app ℤ () ![1, 0]) 1 ≠ _
  simp only [point, PolynomialBasisFamily.natural_app, Fin.sum_univ_two]
  decide

/-- No actual Part I comparison with the displayed endpoint functions can make
the wrong lawful state arrow satisfy the original comparison square. -/
theorem no_wrong_primitiveComparison :
    ¬ ∃ c : SemanticChanges.PrimitiveComparison ((point 1).primitiveChange ℤ)
        ((point (lower * upper)).primitiveChange ℤ),
      c.sourceIso.hom.hom.onSort () =
        (PolynomialBasisFamily.natural ((family upper)⁻¹)).app ℤ () ∧
      c.targetIso.hom.hom.onSort () =
        (PolynomialBasisFamily.natural ((family lower)⁻¹)).app ℤ () := by
  rintro ⟨c, hs, ht⟩
  have h := congrFun (c.comm () ![1, 0]) 1
  change (point (lower * upper)).change.val.val.app ℤ () (c.sourceIso.hom.hom.onSort () ![1, 0]) 1 =
    c.targetIso.hom.hom.onSort () ((point 1).change.val.val.app ℤ () ![1, 0]) 1 at h
  rw [hs, ht] at h
  exact wrong_actual_square_at_e0 h

end SHIGURE.PolynomialRealizations.MovingBasisRankTwoExamples
