import Formal.SHIGURE.Part2.Families.StructuredDescent
import Formal.SHIGURE.Part2.Families.SchemeLawExamples
/-! # Structured descent on the two principal opens of Spec ℤ

The rank-one carrier retains a nonempty nullary operation and its written
vanishing Law. The comparison descends all compatible maps, including the
noninvertible zero endomorphism, on the original cover D(2), D(3).
-/

namespace SHIGURE.RealizationFamilies.StructuredDescentExamples

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open Scheme.Modules SchemeLawExamples

noncomputable section

/-- The two denominators of the arithmetic open cover. -/
private def denominator (i : Bool) : ℤ := if i then 3 else 2

/-- Two and three generate the unit ideal, independently of the chosen presentation. -/
private theorem top_of_two_three (I : Ideal ℤ) (two : (2 : ℤ) ∈ I) (three : (3 : ℤ) ∈ I) :
    I = ⊤ := by
  apply (Ideal.eq_top_iff_one I).2
  have h : (3 : ℤ) - 2 ∈ I := I.sub_mem three two
  norm_num only at h
  exact h

/-- The arithmetic opens cover because 3 − 2 = 1. -/
private theorem denominator_span : Ideal.span (Set.range denominator) = ⊤ :=
  top_of_two_three _ (Ideal.subset_span ⟨false, rfl⟩) (Ideal.subset_span ⟨true, rfl⟩)

/-- The actual principal open cover D(2), D(3) of Spec ℤ. -/
def integerCover : (Spec (CommRingCat.of ℤ)).OpenCover :=
  (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of ℤ)
    denominator denominator_span).openCover

/-- The rank-one actual realization with its designated zero section. -/
def integerRealization :
    allSchemeRealizations vanishingSectionLaws (fun _ => 1) (Spec (CommRingCat.of ℤ)) :=
  ⟨(⟨𝟙 _⟩, sectionStructure 0), zeroSection_schemeRealizationProperty⟩

/-- The structured comparison on the original arithmetic open cover. -/
abbrev integerComparison :=
  (schemeRealizationsPseudofunctor vanishingSectionLaws (fun _ => 1)).toDescentData integerCover.f

/-- Independently specified compatible local structured objects descend. -/
theorem integerObjectDescent (D :
    (schemeRealizationsPseudofunctor vanishingSectionLaws (fun _ => 1)).DescentData integerCover.f) :
    ∃ A, Nonempty (integerComparison.obj A ≅ D) := by
  letI := zariskiRealizationComparison_isEquivalence vanishingSectionLaws (fun _ => 1) integerCover
  exact ⟨integerComparison.objPreimage D, ⟨integerComparison.objObjPreimageIso D⟩⟩

/-- Every compatible map between the nonzero rank-one restrictions descends uniquely. -/
theorem integerMapDescent
    (m : integerComparison.obj integerRealization ⟶ integerComparison.obj integerRealization) :
    ∃! f : integerRealization ⟶ integerRealization, integerComparison.map f = m := by
  letI := zariskiRealizationComparison_isEquivalence vanishingSectionLaws (fun _ => 1) integerCover
  refine ⟨integerComparison.preimage m, integerComparison.map_preimage m, ?_⟩
  intro f h
  exact integerComparison.map_injective (h.trans (integerComparison.map_preimage m).symm)

/-- The zero carrier map preserves the designated zero section. -/
private def zeroStructureMap : SchemeTensorStructure.Hom (sectionStructure 0) (sectionStructure 0) where
  onSort _ := 0
  preservesTotal _ := by simp only [sectionStructure, CategoryTheory.Limits.comp_zero]
  preservesQuantity q := nomatch q

/-- A genuine noninvertible structured endomorphism, retaining the coefficient base map. -/
def integerZeroEnd : integerRealization ⟶ integerRealization :=
  ObjectProperty.homMk (𝟙 _, zeroStructureMap)

/-- The unit sheaf over the arithmetic base has distinct zero and identity maps. -/
private theorem unit_zero_ne_identity :
    (0 : unitModule (Spec (CommRingCat.of ℤ)) ⟶ _) ≠ 𝟙 _ := by
  intro carrier
  have lawEq := congrArg (fun f : unitModule (Spec (CommRingCat.of ℤ)) ⟶
      unitModule (Spec (CommRingCat.of ℤ)) =>
    SatisfiesSchemeLaws vanishingSectionLaws (𝟙 _) (sectionStructure f)) carrier
  exact identitySection_not_satisfiesSchemeLaws (lawEq.mp zeroSection_satisfiesSchemeLaws)

/-- The structured map retains the nonzero arithmetic carrier. -/
private theorem integerZeroEnd_ne_identity : integerZeroEnd ≠ 𝟙 integerRealization := by
  intro h
  apply unit_zero_ne_identity
  exact congrArg (fun f => f.hom.2.onSort ()) h


/-- Faithfulness retains distinction from the identity, without unfolding a descent functor. -/
private theorem faithful_map_ne_identity {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) [F.Faithful] {A : C} (f : A ⟶ A) (h : f ≠ 𝟙 A) :
    F.map f ≠ 𝟙 (F.obj A) := by
  intro e
  exact h (F.map_injective (e.trans (F.map_id A).symm))

/-- The two actual structured endomorphisms remain distinct after restriction. -/
theorem integerComparison_zero_ne_identity :
    integerComparison.map integerZeroEnd ≠ 𝟙 (integerComparison.obj integerRealization) := by
  letI := zariskiRealizationComparison_isEquivalence vanishingSectionLaws (fun _ => 1) integerCover
  exact faithful_map_ne_identity integerComparison integerZeroEnd integerZeroEnd_ne_identity

end
end SHIGURE.RealizationFamilies.StructuredDescentExamples
