import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonAffinePullback

/-! # The same original carrier maps on an affine restriction -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations SemanticChanges

variable {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel X S m d.toSheaf) (B : SheafPolynomialModel X T n e.toSheaf)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ A.str.carrier s)
    (b : ∀ t, RealizationFamilies.Marked.freeModuleSheaf X (n t) ≅ B.str.carrier t)
    (i : Interpretation S T) (H : SheafPolynomialCarrierMaps i A B) (f : Y ⟶ X)

local notation "M" =>
  freeChartCarrierMatricesEquiv m n A.str.carrier B.str.carrier a b i.onSort H

/-- Read preservation of the actual restricted maps as preservation of
the original rectangular matrices after the same section-ring map. -/
theorem originalChartPreserves_of_pullback
    (preserves : SheafPolynomialPreserves i (A.pullback f) (B.pullback f)
      (fun s => (Scheme.Modules.pullback f).map (H s))) :
    LinearPreservesAll i ((A.toChartNaturalModel d a).baseChange f.appTop.hom)
      ((B.toChartNaturalModel e b).baseChange f.appTop.hom) ((M).map f.appTop.hom).toNatural := by
  let af := canonicalPulledFrame m A.str.carrier a f
  let bf := canonicalPulledFrame n B.str.carrier b f
  let Hf : SheafPolynomialCarrierMaps i (A.pullback f) (B.pullback f) :=
    fun s => (Scheme.Modules.pullback f).map (H s)
  have read : freeChartCarrierMatricesEquiv m n (A.pullback f).str.carrier
      (B.pullback f).str.carrier af bf i.onSort Hf = (M).map f.appTop.hom := by
    funext s
    exact originalFramedMatrix_pullback m n A.str.carrier B.str.carrier a b f s (i.onSort s) (H s)
  have sectionMap : (f.appLE ⊤ ⊤ (by simp)).hom = f.appTop.hom :=
    congrArg CommRingCat.Hom.hom (f.appLE_eq_app (U := ⊤))
  have readA : (A.pullback f).toChartNaturalModel d af =
      (A.toChartNaturalModel d a).baseChange f.appTop.hom :=
    (A.toChartNaturalModel_pullback d a f).trans
      (congrArg (fun g => (A.toChartNaturalModel d a).baseChange g) sectionMap)
  have readB : (B.pullback f).toChartNaturalModel e bf =
      (B.toChartNaturalModel e b).baseChange f.appTop.hom :=
    (B.toChartNaturalModel_pullback e b f).trans
      (congrArg (fun g => (B.toChartNaturalModel e b).baseChange g) sectionMap)
  have h := (freeChart_preserves_iff d e (A.pullback f) (B.pullback f) af bf i Hf).1 preserves
  change LinearPreservesAll i ((A.pullback f).toChartNaturalModel d af)
    ((B.pullback f).toChartNaturalModel e bf)
    (freeChartCarrierMatricesEquiv m n (A.pullback f).str.carrier
      (B.pullback f).str.carrier af bf i.onSort Hf).toNatural at h
  rwa [readA, readB, read] at h

end SHIGURE.ConstrainedChanges
