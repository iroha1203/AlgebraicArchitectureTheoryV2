import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedCarrierGL
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartEndpoints
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
import Formal.SHIGURE.Part2.Marked.TwoThreeLocalBasis

/-! # Separate lawful identifications of the same proper fixed reduct -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateChartEndpoints

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges PolynomialIndexedEndpointMatrices
open ActualModelExamples SheafPolynomialQuadraticExamples SheafPolynomialTwoThreeDescentExamples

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

private theorem inclusion_onSort_injective : Function.Injective inclusion.onSort := by
  intro a b _
  change Unit at a b
  exact Subsingleton.elim a b

private def properInclusion : Subsignature K signature :=
  ⟨inclusion, ⟨inclusion_onSort_injective, (fun f => nomatch f), (fun r => nomatch r),
    (fun p => nomatch p), (fun q => nomatch q)⟩⟩

private abbrev translation : Interpretation K.emptyTheory theory := properInclusion.val.toInterpretation

local instance fixedRelEmpty : IsEmpty K.emptyTheory.signature.Rel := inferInstanceAs (IsEmpty Empty)
local instance fixedPartialEmpty : IsEmpty K.emptyTheory.signature.Partial := inferInstanceAs (IsEmpty Empty)

private def fixedDegree : PrimitiveDegreeBounds K where
  total f := nomatch f
  quantity q := nomatch q

private def ambientDegree : PrimitiveDegreeBounds signature where
  total
    | .mix => 2
    | .zero => 0
    | .observe => 0
  quantity _ := 2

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

private noncomputable def fixedFrame (s : K.SortType) :
    Marked.freeModuleSheaf base 1 ≅ fixedModel.str.carrier s :=
  show Marked.freeModuleSheaf base 1 ≅ line from Marked.Examples.twoThreeRankOneFreeIso base

private noncomputable def ambientFrame (s : signature.SortType) :
    Marked.freeModuleSheaf base 1 ≅ globalModel.str.carrier s :=
  Marked.Examples.twoThreeRankOneFreeIso base

private noncomputable def mark (b : Bool) : SheafPolynomialEndpointIso translation fixedModel globalModel where
  onSort s := by
    change line ≅ line
    exact if b then negativeIdentityIso line else Iso.refl line
  preserves := by
    intro Y g
    exact ⟨(fun f => nomatch f), (fun rel => nomatch rel), (fun p => nomatch p),
      (fun p => nomatch p), (fun q => nomatch q)⟩

private noncomputable def classifier :=
  basisEquiv (R := ℤ) (S := K.emptyTheory) (T := theory) (m := fun _ => 1) (n := fun _ => 1)
    fixedDegree ambientDegree fixedModel globalModel fixedFrame ambientFrame translation (fun _ => rfl)

private noncomputable def separateMatrices (b : Bool) := classifier (mark b)

private theorem parameterSign_nontrivial : (𝟙 line : line ⟶ line) ≠ -𝟙 line := by
  intro equal
  let sections := (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv
  have values := congrArg (fun h : line ⟶ line => sections (h.val.app (op ⊤) (1 : Γ(base, ⊤)))) equal
  change sections 1 = sections (-1) at values
  norm_num only [map_one, map_neg] at values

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

section Overlap

open PolynomialCandidatePointPairwise.RawPairwiseGL PolynomialCandidateComparisonFrames

private abbrev sourceCarrier := (fixedModel.pullback overlapMap).str.carrier ()
private abbrev ambientCarrier := overlapUnframed.str.carrier SortName.parameter

private noncomputable def sourceOverlapFrame :
    Marked.freeModuleSheaf overlapScheme 1 ≅ sourceCarrier :=
  pullFreeFrame overlapMap (fixedFrame ())

private noncomputable def firstAmbientFrame :
    Marked.freeModuleSheaf overlapScheme 1 ≅ ambientCarrier :=
  pullFreeFrame overlapMap (ambientFrame SortName.parameter)

private noncomputable def secondAmbientFrame :
    Marked.freeModuleSheaf overlapScheme 1 ≅ ambientCarrier :=
  firstAmbientFrame ≪≫ negativeIdentityIso ambientCarrier

private noncomputable def fixedOverlapMark (b : Bool) : sourceCarrier ≅ ambientCarrier :=
  ((mark b).pullback overlapMap).onSort ()

private noncomputable def firstFixedGL (b : Bool) :=
  framedCarrierIsoEquiv sourceOverlapFrame firstAmbientFrame (fixedOverlapMark b)

private noncomputable def secondFixedGL (b : Bool) :=
  framedCarrierIsoEquiv sourceOverlapFrame secondAmbientFrame (fixedOverlapMark b)

private noncomputable def overlapTransitionGL :=
  framedCarrierIsoEquiv firstAmbientFrame secondAmbientFrame (Iso.refl _)

private theorem overlapMarks_distinct : fixedOverlapMark false ≠ fixedOverlapMark true := by
  intro equal
  have hom := congrArg Iso.hom equal
  change (Scheme.Modules.pullback overlapMap).map (𝟙 line) =
    (Scheme.Modules.pullback overlapMap).map (-𝟙 line) at hom
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_neg, CategoryTheory.Functor.map_id] at hom
  let u : ambientCarrier ≅ unitModule overlapScheme :=
    firstAmbientFrame.symm ≪≫ Marked.Examples.twoThreeRankOneFreeIso overlapScheme
  have pos : u.inv ≫ 𝟙 ambientCarrier ≫ u.hom = 𝟙 (unitModule overlapScheme) :=
    (congrArg (fun h => u.inv ≫ h) (Category.id_comp u.hom)).trans u.inv_hom_id
  have neg : u.inv ≫ (-𝟙 ambientCarrier) ≫ u.hom = -𝟙 (unitModule overlapScheme) :=
    (by rw [Preadditive.neg_comp, Preadditive.comp_neg]; exact congrArg Neg.neg pos)
  have opposite : (𝟙 ambientCarrier : ambientCarrier ⟶ ambientCarrier) = -𝟙 ambientCarrier := hom
  have moved := pos.symm.trans
    ((congrArg (fun h : ambientCarrier ⟶ ambientCarrier => u.inv ≫ h ≫ u.hom) opposite).trans neg)
  let rational : Γ(overlapScheme, ⊤) →+* ℚ :=
    overlapToRational.comp (Scheme.ΓSpecIso (.of OverlapRing)).commRingCatIsoToRingEquiv.toRingHom
  have signs := congrArg (fun h : unitModule overlapScheme ⟶ unitModule overlapScheme =>
    rational (h.val.app (op ⊤) (1 : Γ(overlapScheme, ⊤)))) moved
  change rational 1 = rational (-1) at signs
  norm_num only [map_one, map_neg] at signs

/-- The actual proper fixed reduct on D(6) has its original preserving
marks. Reading the same mark in a signed ambient frame satisfies both
matrix equations. Substituting the other lawful mark fails that same square. -/
theorem properFixedReduct_signed_overlap :
    (∀ b : Bool,
      overlapTransitionGL * firstFixedGL b = secondFixedGL b ∧
        (secondFixedGL b)⁻¹ * overlapTransitionGL = (firstFixedGL b)⁻¹) ∧
    overlapTransitionGL * firstFixedGL false ≠ secondFixedGL true := by
  have forward (b : Bool) : overlapTransitionGL * firstFixedGL b = secondFixedGL b := by
    simpa only [Iso.trans_refl] using
      framedCarrierIsoEquiv_comp sourceOverlapFrame firstAmbientFrame secondAmbientFrame
        (fixedOverlapMark b) (Iso.refl _)
  refine ⟨fun b => ⟨forward b, ?_⟩, ?_⟩
  · apply mul_right_cancel (b := firstFixedGL b)
    rw [mul_assoc, forward, inv_mul_cancel, inv_mul_cancel]
  · rw [forward]
    intro bad
    exact overlapMarks_distinct ((framedCarrierIsoEquiv sourceOverlapFrame secondAmbientFrame).injective bad)

end Overlap

end SHIGURE.ConstrainedChanges.PolynomialCandidateChartEndpoints
