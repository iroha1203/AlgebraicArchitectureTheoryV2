import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartEndpoints
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
import Formal.SHIGURE.Part2.Marked.TwoThreeLocalBasis

/-! # Separate lawful identifications of the same proper fixed reduct -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateChartEndpoints

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges PolynomialIndexedEndpointMatrices
open ActualModelExamples SheafPolynomialQuadraticExamples SheafPolynomialTwoThreeDescentExamples

/-- The proper fixed signature retains only the original parameter sort. -/
private def K : Signature.{0} where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity f := nomatch f
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- Include that parameter under its actual ambient sort name. -/
private def inclusion : SignatureNames K signature where
  onSort _ := .parameter
  onTotal f := nomatch f
  onRel r := nomatch r
  onPartial p := nomatch p
  onQuantity q := nomatch q
  totalArity f := nomatch f
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- The proper fixed signature embeds its selected sort. -/
private theorem inclusion_onSort_injective : Function.Injective inclusion.onSort := by
  intro a b _
  change Unit at a b
  exact Subsingleton.elim a b

/-- The fixed parameter is a named subsignature of the original model. -/
private def properInclusion : Subsignature K signature :=
  ⟨inclusion, ⟨inclusion_onSort_injective, (fun f => nomatch f), (fun r => nomatch r),
    (fun p => nomatch p), (fun q => nomatch q)⟩⟩

/-- Use the original named inclusion to compare the proper fixed reduct with the full model. -/
private abbrev translation : Interpretation K.emptyTheory theory := properInclusion.val.toInterpretation

/-- Signature instance for Definition 8.5. An empty relation type removes relation checks when
comparing distinct identifications of the same fixed reduct. -/
local instance fixedRelEmpty : IsEmpty K.emptyTheory.signature.Rel := inferInstanceAs (IsEmpty Empty)
/-- The proper fixed signature has no partial operation names. -/
local instance fixedPartialEmpty : IsEmpty K.emptyTheory.signature.Partial := inferInstanceAs (IsEmpty Empty)

/-- The proper parameter-only signature has no primitive degree constraints. -/
private def fixedDegree : PrimitiveDegreeBounds K where
  total f := nomatch f
  quantity q := nomatch q

/-- Use the bounded original nonlinear quadratic model. -/
private def ambientDegree : PrimitiveDegreeBounds signature where
  total
    | .mix => 2
    | .zero => 0
    | .observe => 0
  quantity _ := 2

/-- Take the actual parameter module of the original model as fixed datum. -/
private noncomputable def fixedModel : SheafPolynomialModel base K.emptyTheory (fun _ => 1) fixedDegree.toSheaf where
  str := {
    carrier := fun _ => line
    total := fun f => nomatch f
    quantity := fun q => nomatch q }
  carrierRank _ := globalModel.carrierRank SortName.parameter
  bounded := ⟨(fun f => nomatch f), (fun q => nomatch q)⟩
  holds := by
    intro Y g law
    exact PEmpty.elim law

/-- The prescribed source frame is the original marked rank-one parameter frame. -/
private noncomputable def fixedFrame (s : K.SortType) :
    Marked.freeModuleSheaf base 1 ≅ fixedModel.str.carrier s :=
  show Marked.freeModuleSheaf base 1 ≅ line from Marked.Examples.twoThreeRankOneFreeIso base

/-- Frame the full original model in each of its original sorts. -/
private noncomputable def ambientFrame (s : signature.SortType) :
    Marked.freeModuleSheaf base 1 ≅ globalModel.str.carrier s :=
  Marked.Examples.twoThreeRankOneFreeIso base

/-- Two lawful marks of the same proper reduct differ by the original parameter sign. -/
private noncomputable def mark (b : Bool) : SheafPolynomialEndpointIso translation fixedModel globalModel where
  onSort s := by
    change line ≅ line
    exact if b then negativeIdentityIso line else Iso.refl line
  preserves := by
    intro Y g
    exact ⟨(fun f => nomatch f), (fun rel => nomatch rel), (fun p => nomatch p),
      (fun p => nomatch p), (fun q => nomatch q)⟩

/-- Read each genuine fixed isomorphism in the prescribed and ambient frames. -/
private noncomputable def classifier :=
  basisEquiv (R := ℤ) (S := K.emptyTheory) (T := theory) (m := fun _ => 1) (n := fun _ => 1)
    fixedDegree ambientDegree fixedModel globalModel fixedFrame ambientFrame translation (fun _ => rfl)

/-- The two concrete marks give their independently preserving chart matrices. -/
private noncomputable def separateMatrices (b : Bool) := classifier (mark b)

/-- An integral scalar test distinguishes identity from the parameter sign. -/
private theorem parameterSign_nontrivial : (𝟙 line : line ⟶ line) ≠ -𝟙 line := by
  intro equal
  let sections := (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv
  have values := congrArg (fun h : line ⟶ line => sections (h.val.app (op ⊤) (1 : Γ(base, ⊤)))) equal
  change sections 1 = sections (-1) at values
  norm_num only [map_one, map_neg] at values

/-- The two proper fixed isomorphisms differ in their original parameter component. -/
private theorem marks_distinct : mark false ≠ mark true := by
  intro equal
  have onSort := congrArg
    (fun c : SheafPolynomialEndpointIso translation fixedModel globalModel => (c.onSort ()).hom) equal
  exact parameterSign_nontrivial onSort

/-- The two independently lawful identifications of the proper fixed
parameter reduct have distinct matrices in the same ambient chart, and
both original identifications (including inverses) are recovered. -/
theorem properFixedReduct_separate_matrices :
    (∀ b, classifier.symm (separateMatrices b) = mark b) ∧
      (separateMatrices false).matrices ≠ (separateMatrices true).matrices :=
  ⟨fun b => classifier.symm_apply_apply (mark b),
    fun h => marks_distinct (classifier.injective (ModelBasisComparison.ext h))⟩

/-- The strict one-frame encoding cannot encode these two named partial
identifications, even though each is lawful on the same actual model. -/
theorem properFixedReduct_no_common_strict_frame :
    ¬ ∃ frame : Marked.freeModuleSheaf base 1 ≅ line,
      fixedFrame () ≪≫ (mark false).onSort () = frame ∧
      fixedFrame () ≪≫ (mark true).onSort () = frame := by
  rintro ⟨frame, left, right⟩
  have equal := congrArg Iso.hom (left.trans right.symm)
  change (fixedFrame ()).hom ≫ 𝟙 line = (fixedFrame ()).hom ≫ (-𝟙 line) at equal
  exact parameterSign_nontrivial ((cancel_epi (fixedFrame ()).hom).1 equal)



end SHIGURE.ConstrainedChanges.PolynomialCandidateChartEndpoints
