import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSpecPullbackData

/-! # The original coefficient map of a test over a cover member -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointLocal

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)
  {Y : Scheme.{u}} (r : cover.I₀) (f : Y ⟶ cover.X r)

local notation "memberTest" => PolynomialEvaluationChart.coverTest T cover r
local notation "chart" => Scheme.toSpecΓ (cover.X r)
local notation "sourceData" => D.chartNativeData r

/-- The actual test map with its original triangle over Spec k. -/
abbrev affineTestOver : Over (Spec (.of k)) :=
  Over.mk (f ≫ (PolynomialEvaluationChart.coverTest T cover r).hom)

/-- The coefficient map of the actual scheme test, retaining its original
k-algebra structure after pullback. -/
def affineTestCoefficientMap :
    letI := SHIGURE.globalSectionsAlgebra memberTest
    letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra memberTest
    letI := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
    letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
    Γ(cover.X r, ⊤) →ₐ[k] Γ(Y, ⊤) :=
  SHIGURE.globalSectionsMap (Over.homMk f rfl : affineTestOver (T := T) (cover := cover) r f ⟶ memberTest)

/-- The candidate of the original affine chart after changing coefficients
to the actual test's global sections. -/
def affineTestCandidate :
    letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
    CandidateDiagram P Γ(Y, ⊤) := by
  letI := SHIGURE.globalSectionsAlgebra memberTest
  letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra memberTest
  letI := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
  letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
  exact (P.chartPointCandidateEquiv (D.point r)).mapCoefficients (affineTestCoefficientMap (T := T) (cover := cover) r f)

/-- The actual relative algebra map uses the underlying map on global
sections along the specified test. -/
theorem affineTestCoefficientMap_toRingHom :
    letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra memberTest
    letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
    (affineTestCoefficientMap (T := T) (cover := cover) r f).toRingHom = f.appTop.hom := rfl

/-- Restriction through the original chart uses the Γ–Spec isomorphism
followed by the same relative coefficient map. -/
theorem affineTestChartAppLE_eq :
    letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra memberTest
    letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
    ((f ≫ chart).appLE ⊤ ⊤ (by simp)).hom =
      (affineTestCoefficientMap (T := T) (cover := cover) r f).toRingHom.comp
        (Scheme.ΓSpecIso (.of Γ(cover.X r, ⊤))).commRingCatIsoToRingEquiv.toRingHom := by
  letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra memberTest
  letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
  let g := f ≫ chart
  let norm := (Scheme.ΓSpecIso (.of Γ(cover.X r, ⊤))).commRingCatIsoToRingEquiv.toRingHom
  have app : g.appLE ⊤ ⊤ (by simp) = g.appTop :=
    (Scheme.Hom.app_eq_appLE g (U := ⊤)).symm
  change (g.appLE ⊤ ⊤ (by simp)).hom =
    (affineTestCoefficientMap (T := T) (cover := cover) r f).toRingHom.comp norm
  calc
    _ = g.appTop.hom := congrArg CommRingCat.Hom.hom app
    _ = f.appTop.hom.comp norm := by
      change (f ≫ chart).appTop.hom = _
      rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
      rfl
    _ = _ := congrArg (fun h => h.comp norm)
      (affineTestCoefficientMap_toRingHom (T := T) (cover := cover) r f).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
