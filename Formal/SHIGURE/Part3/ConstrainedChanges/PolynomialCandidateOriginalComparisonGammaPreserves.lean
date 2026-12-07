import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonAffinePreserves
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonResidualLocality

/-! # Reflection of original primitive graphs along the Γ–Spec unit -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations SemanticChanges

variable {X : Scheme.{u}} {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel (Spec Γ(X, ⊤)) S m d.toSheaf)
    (B : SheafPolynomialModel (Spec Γ(X, ⊤)) T n e.toSheaf)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec Γ(X, ⊤)) (m s) ≅ A.str.carrier s)
    (b : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec Γ(X, ⊤)) (n t) ≅ B.str.carrier t)
    (i : Interpretation S T) (H : SheafPolynomialCarrierMaps i A B)

include a b in
/-- A pulled comparison on an arbitrary original cover member determines
the primitive graphs of its original affine raw maps. Every chart
coefficient is separated by the genuine affine cover of that member. -/
theorem originalPreserves_of_toSpecΓ
    (preserves : SheafPolynomialPreserves i (A.pullback X.toSpecΓ) (B.pullback X.toSpecΓ)
      (fun s => (Scheme.Modules.pullback X.toSpecΓ).map (H s))) :
    SheafPolynomialPreserves i A B H := by
  apply (freeChart_preserves_iff d e A B a b i H).2
  let A₀ := A.toChartNaturalModel d a
  let B₀ := B.toChartNaturalModel e b
  let M := freeChartCarrierMatricesEquiv m n A.str.carrier B.str.carrier a b i.onSort H
  let f := X.toSpecΓ
  have injective : Function.Injective f.appTop.hom := by
    change Function.Injective X.toSpecΓ.appTop.hom
    rw [Scheme.toSpecΓ_appTop]
    exact (Scheme.ΓSpecIso Γ(X, ⊤)).commRingCatIsoToRingEquiv.injective
  change LinearPreservesAll i A₀ B₀ M.toNatural
  apply linearPreservesAll_of_affineCover i A₀ B₀ M f.appTop.hom injective
  intro j
  let u := X.affineCover.f j
  let g := u ≫ f
  have localPreserves : SheafPolynomialPreserves i (A.pullback g) (B.pullback g)
      (fun s => (Scheme.Modules.pullback g).map (H s)) :=
    originalPreserves_pullback_comp i H f u preserves
  have localChart := originalChartPreserves_of_pullback d e A B a b i H g localPreserves
  have sectionMap : g.appTop.hom = u.appTop.hom.comp f.appTop.hom :=
    congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_appTop u f)
  rw [sectionMap] at localChart
  exact localChart

end SHIGURE.ConstrainedChanges
