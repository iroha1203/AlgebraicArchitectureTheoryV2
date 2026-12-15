import Formal.SHIGURE.Part2.Marked.ChartExamples
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftRealization
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftExamples

/-!
# Two fibers of one marked realization chart in Theorem 12.2

Implementation notes. Keep the basis, the primitive and the Law fixed
on the rank-one chart of Theorem 6.5. Doubling the nullary operation
vanishes modulo two. Over the integers modulo four the same Law forces
its coefficient to be even. A constant Law on the identity map would
exclude the entire chart and could not distinguish these two fibers.
-/

noncomputable section
namespace SHIGURE.FamilyLift
open RealizationFamilies RealizationFamilies.Marked
open RealizationFamilies.Marked.ChartExamples SquareZero

/-- The single tensor Law of the example in Setting 12.1 acts on the
actual primitive of the marked chart, with the scalar fixed over ℤ. -/
def twiceSectionLaws : AffineLawPresentation ℤ sectionSignature :=
  { vanishingSectionLaws with
    tensorLaw := fun _ => { vanishingSectionLaw with left := .smul 2 (.total ()) } }

/-- Every residue coefficient gives a normalized realization of the same
Law in Setting 12.1 since the scalar two vanishes after reduction. -/
def reducedSection (c : ZMod 2) :
    NormalizedMarkedFreeRealization (R := ZMod 2) ℤ singleChart twiceSectionLaws := by
  let D := dataOfAssignment ℤ singleChart (fun _ => c)
  refine ⟨D, dataOfAssignment_normalized ℤ singleChart _, ?_, fun i => nomatch i⟩
  intro i
  change algebraMap ℤ (ZMod 2) 2 • PiTensorProduct.lift (D.realization.total ()) = 0
  rw [map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_smul]

/-- The integral zero section from Chapter 6 satisfies the doubled Law,
giving the starting point for a lift along the reduction of Setting 12.1. -/
private def integralSection :
    NormalizedMarkedFreeRealization (R := ℤ) ℤ singleChart twiceSectionLaws := by
  refine ⟨assignedData 0, assignedData_normalized 0, ?_, fun i => nomatch i⟩
  intro i
  have h := zeroAssignment_satisfies.1 ()
  change PiTensorProduct.lift ((assignedData 0).realization.total ()) = 0 at h
  change algebraMap ℤ ℤ 2 • PiTensorProduct.lift ((assignedData 0).realization.total ()) = 0
  rw [h, smul_zero]

/-- Specializing the integral point twice retains the chosen basis and
the zero primitive of the reduced section in Theorem 12.2. -/
private theorem zero_section_lifts :
    Nonempty (Solutions (normalizedMap ℤ singleChart twiceSectionLaws modTwo)
      (reducedSection 0)) := by
  let e := chartHomOfRealization ℤ singleChart twiceSectionLaws integralSection
  have he : assignmentOfChartHom ℤ singleChart twiceSectionLaws e = fun _ => (0 : ℤ) :=
    (assignmentOfChartHom_chartHomOfRealization ℤ singleChart twiceSectionLaws
      integralSection).trans (coordinates_dataOfAssignment ℤ singleChart (fun _ => (0 : ℤ)))
  let f := (Algebra.ofId ℤ (ZMod 4)).comp e
  refine ⟨⟨chartPointEquiv ℤ singleChart twiceSectionLaws f, ?_⟩⟩
  rw [← chartPointEquiv_natural]
  apply Subtype.ext
  change dataOfAssignment ℤ singleChart
      (assignmentOfChartHom ℤ singleChart twiceSectionLaws (modTwo.comp f)) =
    dataOfAssignment ℤ singleChart (fun _ => (0 : ZMod 2))
  apply congrArg (dataOfAssignment ℤ singleChart)
  funext z
  change modTwo ((Algebra.ofId ℤ (ZMod 4))
    (assignmentOfChartHom ℤ singleChart twiceSectionLaws e z)) = 0
  rw [he, map_zero, map_zero]

/-- There are no input basis positions for the nullary operation of Construction 6.4. -/
private def sectionInputs (i : TensorPosition ([] : List sectionSignature.SortType)) : Fin 1 :=
  nomatch i.2

/-- The output entry of the unique nullary primitive in Construction 6.4. -/
private def sectionEntry : ChartVariable singleChart :=
  Sum.inr ⟨Sum.inl (), 0, sectionInputs⟩

/-- Evaluating the tensor Law on the empty input gives the restriction
on every prospective lift in Theorem 12.2, in its own carrier basis. -/
private theorem twice_section_entry (X :
    NormalizedMarkedFreeRealization (R := ZMod 4) ℤ singleChart twiceSectionLaws) :
    2 * X.val.coordinates singleChart sectionEntry = 0 := by
  have h := X.property.2.1 ()
  change algebraMap ℤ (ZMod 4) 2 • PiTensorProduct.lift (X.val.realization.total ()) = 0 at h
  rw [map_ofNat] at h
  have v := LinearMap.congr_fun h (PiTensorProduct.tprod (ZMod 4)
    (fun i => X.val.carrierBasis i.1 (sectionInputs i)))
  rw [LinearMap.smul_apply, PiTensorProduct.lift.tprod, LinearMap.zero_apply] at v
  have w := congrArg (fun x => (X.val.carrierBasis ()).repr x (0 : Fin 1)) v
  dsimp only at w
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero (X.val.carrierBasis ()).repr, Finsupp.zero_apply] at w
  exact w

/-- Theorem 12.2 on the rank-one chart. A lift of the marked section
requires its coefficient to be the reduction of an even element. -/
theorem section_obstruction_zero_iff (c : ZMod 2) :
    obstruction modTwo (chartPointEquiv ℤ singleChart twiceSectionLaws)
      (reducedSection c) MarkedLift.surjective_modTwo = 0 ↔ c = 0 := by
  rw [realZero singleChart twiceSectionLaws modTwo _ MarkedLift.surjective_modTwo four_square]
  constructor
  · rintro ⟨x⟩
    have h := realLifts_reduce singleChart twiceSectionLaws modTwo (reducedSection c) x sectionEntry
    have hc : (reducedSection c).val.coordinates singleChart = fun _ => c :=
      coordinates_dataOfAssignment ℤ singleChart (fun _ => c)
    rw [hc] at h
    have even : ∀ a : ZMod 4, 2 * a = 0 → modTwo a = 0 := by decide
    exact h.symm.trans (even _ (twice_section_entry x.val))
  · rintro rfl
    exact zero_section_lifts

/-- The two reduced realizations in Theorem 12.2 differ only in the
primitive coefficient. Their specified classes have opposite vanishing tests. -/
theorem section_obstruction_pair :
    obstruction modTwo (chartPointEquiv ℤ singleChart twiceSectionLaws)
      (reducedSection 0) MarkedLift.surjective_modTwo = 0 ∧
    obstruction modTwo (chartPointEquiv ℤ singleChart twiceSectionLaws)
      (reducedSection 1) MarkedLift.surjective_modTwo ≠ 0 :=
  ⟨(section_obstruction_zero_iff 0).mpr rfl,
    fun h => one_ne_zero ((section_obstruction_zero_iff 1).mp h)⟩

end SHIGURE.FamilyLift
