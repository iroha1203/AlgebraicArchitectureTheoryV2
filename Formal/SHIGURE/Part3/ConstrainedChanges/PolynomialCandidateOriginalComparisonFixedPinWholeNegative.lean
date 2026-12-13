import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFixedPinWholeExample
import Formal.SHIGURE.Part2.Marked.TwoThreeLocalBasis
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholePin

/-! # The same whole quadratic comparison rejects a changed fixed pin -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples RawPairwiseGL PolynomialCandidateComparisonFrames

/-- Keep the quadratic cover data unchanged to isolate the effect of negating a fixed pin in
Definition 8.5. -/
private abbrev D := originalPairwise
/-- Use the whole identity comparison as the fixed map when testing the altered target of Definition
8.5. -/
private abbrev W := originalQuadraticIdentityComparison
/-- Identify the quadratic shape with itself to read the same chart on both sides of the sign test
in Theorem 8.6. -/
private abbrev sameShape : quadraticSpec.shape = quadraticSpec.shape := rfl
/-- Reindex by reflexivity so the changed fixed pin is tested against the original generators of
Definition 8.5. -/
private abbrev ρ := PolynomialCandidateCommonShape.quiverOfEq sameShape
/-- The identity interpretation keeps the fixed sort unchanged while its target pin varies in
Definition 8.5. -/
private abbrev a (z : quadraticSpec.shape.Vertex) := Interpretation.identity (quadraticSpec.theory z)
/-- Use identity on vertex theories as the base of the negated pin test in Theorem 8.6. -/
private abbrev α (z : quadraticSpec.shape.Vertex) : quadraticSpec.theory z ≅ quadraticSpec.theory z :=
  Iso.refl _
/-- Identify the identity interpretation with the base arrow needed for the fixed pin matrix test of
Theorem 8.6. -/
private theorem ha (z : quadraticSpec.shape.Vertex) : Theory.ofInterpretation (a z) = (α z).hom :=
  Theory.ofInterpretation_id _
/-- Use the identity laws to supply the generator squares required by the pin readout of Theorem
8.6. -/
private theorem q (e : quadraticSpec.shape.Edge) :
    Theory.ofInterpretation (quadraticSpec.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (quadraticSpec.interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e)) := by
  rcases e with ⟨x, y, f⟩
  exact (Category.comp_id _).trans (Category.id_comp _).symm
/-- Identity on sorts aligns ranks for reading the negated target in the original frame in Theorem
8.6. -/
private abbrev ranks (z : quadraticSpec.shape.Vertex) (s : (quadraticSpec.signature z).SortType) :
    quadraticSpec.rank z ((a z).onSort s) = quadraticSpec.rank z s := rfl

/-- Use the sole quadratic block to select a component of the fixed identification in Definition
8.5. -/
private abbrev block : quadraticSpec.FixedBlock := ()
/-- Choose the fixed sort mapping to the parameter carrier to test sign sensitivity in Definition
8.5. -/
private abbrev fixedSort : (quadraticSpec.fixedSignature block).SortType := false
/-- Locate the quadratic block's vertex for the whole endpoint acting on the pin in Theorem 8.6. -/
private abbrev z := quadraticSpec.fixedVertex block
/-- Follow the fixed inclusion to the ambient parameter sort for the target frame of Theorem 8.6. -/
private abbrev t := (quadraticSpec.fixedNames block).val.onSort fixedSort
/-- Select D(3) to detect failure of the fixed pin equation on one member of the cover in Theorem
8.6. -/
private abbrev three : localCover.I₀ := (1 : Fin 2)
/-- Use the scheme of the D(3) chart to compare the two module maps by rational evaluation in
Theorem 8.6. -/
private abbrev U := localCover.X three
/-- The prescribed rank one gives a free source line on D(3) for the monomorphism test in Theorem
8.6. -/
private abbrev free := Marked.freeModuleSheaf U 1
/-- Take the global parameter component of the fixed identification as the pin to negate in
Definition 8.5. -/
private abbrev p := D.originalFixedComparisonPin block fixedSort
/-- Use the D(3) restriction of the quadratic identification to distinguish opposite pins in Theorem
8.6. -/
private abbrev localPin := D.originalLocalFixedComparisonPin block fixedSort three
/-- Align the target frame by the identity interpretation's rank equality for the matrix test in
Theorem 8.6. -/
private abbrev targetFrame := rankFrame (ranks z t) (D.frame three z ((a z).onSort t))
/-- Read maps from the free line in the aligned target frame so matrix equality detects pin equality
in Theorem 8.6. -/
private abbrev targetRead := freeChartLinearMapMatrixEquiv (Iso.refl free) targetFrame

/-- Use the common localization to evaluate D(3) sections in the rationals for the sign test in
Theorem 8.6. -/
private noncomputable def rationalAtThree : Γ(U, ⊤) →+* ℚ :=
  overlapToRational.comp
    ((Scheme.ΓSpecIso (.of OverlapRing)).commRingCatIsoToRingEquiv.toRingHom.comp
      overlapToThree.appTop.hom)

/-- A monomorphism from the free line on the original D(3) chart
is distinct from its negative, as detected by the same rational point. -/
theorem quadraticCoverThree_mono_ne_neg {A : U.Modules} (f : free ⟶ A) [Mono f] : f ≠ -f := by
  intro bad
  have opposite : (𝟙 free : free ⟶ free) = -𝟙 free := by
    apply (cancel_mono f).1
    simpa only [Preadditive.neg_comp, Category.id_comp] using bad
  let u := Marked.Examples.twoThreeRankOneFreeIso U
  have equal := congrArg (fun h : free ⟶ free => u.inv ≫ h ≫ u.hom) opposite
  simp only [Category.id_comp, Preadditive.comp_neg, Preadditive.neg_comp, Iso.inv_hom_id] at equal
  have signs := congrArg (fun h : unitModule U ⟶ unitModule U =>
    rationalAtThree (h.val.app (op ⊤) (1 : Γ(U, ⊤)))) equal
  change rationalAtThree 1 = rationalAtThree (-1) at signs
  norm_num only [map_one, map_neg] at signs

/-- Apply the rational sign test to the local fixed isomorphism, which is monic, in the example for
Theorem 8.6. -/
private theorem localPin_ne_negative : localPin ≠ -localPin := by
  haveI : IsIso localPin := by
    dsimp only [localPin, originalLocalFixedComparisonPin]
    infer_instance
  exact quadraticCoverThree_mono_ne_neg localPin

/-- Use additive pullback and pin recovery to read the negated target on D(3) in Theorem 8.6. -/
private theorem chartPin_negative : D.originalChartPin three z t (-p) = -localPin := by
  have reads : D.originalChartPin three z t (-p) = -(D.originalChartPin three z t p) := by
    simp only [originalChartPin, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
  exact reads.trans (congrArg Neg.neg (D.originalChartPin_fixed block fixedSort three))

/-- On D(3), the GL read from the actual whole identity comparison carries
the original pin to its original target matrix and rejects the negated target. -/
theorem originalQuadraticIdentityComparison_rejects_negatedFixedPin_matrix :
    ((D.originalWholeChartGL D sameShape a α ha W ranks z three).matrices t).val *
      freeChartLinearMapMatrixEquiv (Iso.refl free) (D.frame three z t)
        (D.originalChartPin three z t p) ≠ targetRead (D.originalChartPin three z t (-p)) := by
  intro bad
  have preserves := originalQuadraticIdentityComparison_preserves_fixedPin fixedSort
  have good := (D.originalWholeChartPin_iff_matrix D sameShape a α ha q W ranks z t p p).1 preserves three
  have square : D.originalChartPin three z t p = D.originalChartPin three z t (-p) :=
    targetRead.injective (good.symm.trans bad)
  have sourceRead : D.originalChartPin three z t p = localPin :=
    D.originalChartPin_fixed block fixedSort three
  exact localPin_ne_negative (sourceRead.symm.trans (square.trans chartPin_negative))

/-- The original whole Execution isomorphism exists independently of the
fixed condition. It fails when the original target pin is negated. -/
theorem originalQuadraticIdentityComparison_rejects_negatedFixedPin :
    p ≫ ((D.originalWholeEndpoint D sameShape a α ha W z).onSort t).hom ≠ -p := by
  intro bad
  exact originalQuadraticIdentityComparison_rejects_negatedFixedPin_matrix
    ((D.originalWholeChartPin_iff_matrix D sameShape a α ha q W ranks z t p (-p)).1 bad three)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
