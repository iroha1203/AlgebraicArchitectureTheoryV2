import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsBundles
import Formal.SHIGURE.Part2.Families.SchemeLawExamples

/-! # Testing the nullary tensor Law after arbitrary fppf restriction -/

noncomputable section
namespace SHIGURE.TensorLaws.Example
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open RealizationFamilies.SchemeLawExamples TensorCover
universe v

/-- The same structure sheaf with a variable specified element. -/
def sectionModel
    (f : unitModule (Spec (CommRingCat.of ℤ)) ⟶ unitModule (Spec (CommRingCat.of ℤ))) :
    QuasiCoherentSchemeTensorStructure (Spec (CommRingCat.of ℤ)) sectionSignature :=
  ⟨sectionStructure f, fun _ => unitModule_isQuasiCoherent _⟩

/-- Only the zero section of the two examples satisfies the written Law. -/
theorem contrast :
    laws vanishingSectionLaws (𝟙 _) (sectionModel 0) ∧
      ¬ laws vanishingSectionLaws (𝟙 _) (sectionModel (𝟙 _)) :=
  ⟨zeroSection_satisfiesSchemeLaws, identitySection_not_satisfiesSchemeLaws⟩

/-- Every cover detects that distinction in the pairwise descent category. -/
theorem local_contrast (U : FppfCover.{0,v} (Spec (CommRingCat.of ℤ))) :
    localLaws vanishingSectionLaws (𝟙 _) U
        ((CoeffPairs.comparison (models sectionSignature) U.f).obj (sectionModel 0)) ∧
      ¬ localLaws vanishingSectionLaws (𝟙 _) U
        ((CoeffPairs.comparison (models sectionSignature) U.f).obj (sectionModel (𝟙 _))) :=
  ⟨(laws_iff _ _ U _).mp contrast.1, fun h => contrast.2 ((laws_iff _ _ U _).mpr h)⟩

/-- The zero section passes the Law with either varying or specified
rank one, but fails a demand for rank zero on the same scheme. -/
theorem bundle_contrast :
    bundles vanishingSectionLaws (fun _ => none) (𝟙 _) (sectionModel 0) ∧
    bundles vanishingSectionLaws (fun _ => some 1) (𝟙 _) (sectionModel 0) ∧
    ¬ bundles vanishingSectionLaws (fun _ => some 0) (𝟙 _) (sectionModel 0) := by
  refine ⟨⟨contrast.1, fun s => ⟨(sectionStructure_rank_one 0 s).1, fun _ h => nomatch h⟩⟩,
    ⟨contrast.1, fun s => ⟨(sectionStructure_rank_one 0 s).1, fun r h => ?_⟩⟩, ?_⟩
  · exact Option.some.inj h ▸ sectionStructure_rank_one 0 s
  · intro h
    have bad := ((h.2 ()).2 0 rfl).ofIso (tildeSelf (R := CommRingCat.of ℤ)).symm
    let p : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
    have hz := (affineTilde_finiteLocallyFreeOfRank_iff _ 0).mp bad |>.2 p
    change Module.rankAtStalk (R := ℤ) ℤ p = 0 at hz
    simp at hz

/-- The same rank test on each covering member still distinguishes
the two specifications even though the written equation is unchanged. -/
theorem local_bundle_contrast (U : FppfCover.{0,v} (Spec (CommRingCat.of ℤ))) :
    let D := (CoeffPairs.comparison (models sectionSignature) U.f).obj (sectionModel 0)
    localBundles vanishingSectionLaws (fun _ => some 1) (𝟙 _) U D ∧
    ¬ localBundles vanishingSectionLaws (fun _ => some 0) (𝟙 _) U D :=
  ⟨(bundles_iff _ _ _ U _).mp bundle_contrast.2.1, fun h =>
    bundle_contrast.2.2 ((bundles_iff _ _ _ U _).mpr h)⟩

end SHIGURE.TensorLaws.Example
