import Formal.SHIGURE.Part2.StackQuantities.FixedSetRelativeSpectrum
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualFormalQuotientCoordinates
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualOriginalAffineQuotients
import Formal.SHIGURE.Part2.StackQuantities.RelativeGeometryCore

/-! # The original fixed-set relative spectrum

The canonical empty-input charts supply the original formal coefficient
quotient, which is compared with the Chapter 5 Law scheme over its base.
-/

noncomputable section

namespace SHIGURE.StackQuantities.FixedSetRelativeSpecComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SchemeDescent
open SHIGURE.Quantities FixedSetResidualCoefficients ResidualCharts ResidualGeometry

universe u

variable {k : Type u} [CommRing k] {sig : SHIGURE.Signature.{u}}
  {A : SHIGURE.Structure sig} (L : Presentation k A)

/-- The canonical generators of each original empty-input Law module. -/
private def originalInputGenerators :
    ∀ l, InputGenerators (baseCarriers L) ((baseLaws L).inputs l) :=
  fun l => canonicalInputGenerators ((baseLaws L).inputs l)

/-- The chosen original input families span their actual input modules. -/
private theorem originalInputGenerators_spans :
    ∀ l, (originalInputGenerators L l).Spans :=
  fun l => canonicalInputGenerators_spans ((baseLaws L).inputs l)

/-- The actual canonical atlas quotient at the original coefficient test. -/
private abbrev originalAffineQuotient :=
  (AffineSymmetricAlgebra (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L)
      (fixedSetSplittingAtlas L) (fixedSetSplittingAtlas_valid L) (baseTest (k := k))
      (baseAffine (k := k)) ⧸
      atlasPieceIdeal (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L)
        (fixedSetSplittingAtlas L) (fixedSetSplittingAtlas_valid L) (baseTest (k := k))
        (fixedSetCanonicalChart L (baseTest (k := k)))
        (fixedSetCommonLawChart L (baseTest (k := k))
          (fixedSetCanonicalChart L (baseTest (k := k)))) (baseAffine (k := k)))

/-- The actual coefficient-test structure ring acts on the canonical quotient. -/
private def originalAffineQuotientAlgebra :
    Algebra Γ(Spec (CommRingCat.of k), ⊤) (originalAffineQuotient L) := by
  change Algebra Γ((baseTest (k := k)).base, (baseAffine (k := k)).1)
    (originalAffineQuotient L)
  infer_instance

/-- The original fixed-set formal quotient maps to the actual canonical
atlas-piece quotient through its actual written quantity coordinates. -/
private def originalFormalQuotientCoordinates :
    letI := originalAffineQuotientAlgebra L
    (baseQuantityAlgebra L ⧸ baseResidualIdeal L (originalInputGenerators L))
      ≃ₐ[Γ(Spec (CommRingCat.of k), ⊤)] originalAffineQuotient L := by
  letI : Algebra k Γ((baseTest (k := k)).base, (baseAffine (k := k)).1) :=
    (fixedSetPrimitiveStructure L).affineAlgebra (baseTest (k := k)) (baseAffine (k := k))
  letI := originalAffineQuotientAlgebra L
  exact formalQuotientCoordinates (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L)
    (fixedSetSplittingAtlas L) (fixedSetSplittingAtlas_valid L) (baseTest (k := k))
    (fixedSetCanonicalChart L (baseTest (k := k)))
    (fixedSetCommonLawChart L (baseTest (k := k))
      (fixedSetCanonicalChart L (baseTest (k := k)))) (baseAffine (k := k))
    (originalInputGenerators L) (originalInputGenerators_spans L)

/-- The actual Law algebra constructed from the fixed-set problem has the
original Chapter 5 Law scheme as its relative spectrum over the original base. -/
def fixedSetRelativeSpecIso :
    Over.mk (((fixedSetQuantityProblem L).lawAlgebra (fixedSetQuantityProblem_valid L)
      (fixedSetSplittingAtlas L) (fixedSetSplittingAtlas_valid L)).algebra
        (⟨Spec (CommRingCat.of k), fixedSetBasePoint⟩ : CoGrothendieck
          (StackGeometry.representedScheme (Spec (CommRingCat.of k))))).projection ≅ L.lawScheme := by
  let C := ((ResidualOnStack.originalLawAlgebra (fixedSetQuantityProblem L)
    (fixedSetQuantityProblem_valid L) (fixedSetSplittingAtlas L)
    (fixedSetSplittingAtlas_valid L)).algebra (baseTest (k := k)))
  letI : Algebra Γ(Spec (CommRingCat.of k), ⊤)
      (C.algebraSheaf.right.val.obj (.op ⊤)) :=
    (C.algebraSheaf.hom.val.app (.op ⊤)).hom.toAlgebra
  letI := originalAffineQuotientAlgebra L
  let e : C.algebraSheaf.right.val.obj (.op ⊤)
      ≃ₐ[Γ(Spec (CommRingCat.of k), ⊤)] originalAffineQuotient L :=
    ResidualOriginalAffineQuotients.chartLawOriginalSectionsAlgEquiv
      (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L)
      (fixedSetSplittingAtlas L) (fixedSetSplittingAtlas_valid L) (baseTest (k := k))
      (fixedSetCanonicalChart L (baseTest (k := k)))
      (fixedSetCommonLawChart L (baseTest (k := k))
        (fixedSetCanonicalChart L (baseTest (k := k))))
      (fixedSetCanonicalChart_operations L (baseTest (k := k)))
      (fixedSetCommonLawChart_inputs L (baseTest (k := k))
        (fixedSetCanonicalChart L (baseTest (k := k)))) (baseAffine (k := k))
  exact FixedSetRelativeSpectrum.spectrumIsoOfAffineQuotient L C
    (originalInputGenerators L) (e.trans (originalFormalQuotientCoordinates L).symm)


end SHIGURE.StackQuantities.FixedSetRelativeSpecComparison
