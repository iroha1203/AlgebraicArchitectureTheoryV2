import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterFreeSource
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapModulePullbackSquare

/-! # The standard source line in a transported parameter square -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory SchemeDescent
open RealizationFamilies PolynomialCandidatePointOverlap

/-- Pull a geometric parameter square along its specified test factorization.
The source edge uses the standard free frame and the target uses the given
carrier comparison of the same geometric edge. -/
theorem freeParameterSquare_along {X₁ X₂ Y Z : Scheme.{u}}
    (p : Y ⟶ X₁) (q : Y ⟶ X₂) (g : Z ⟶ Y)
    (gp : Z ⟶ X₁) (gq : Z ⟶ X₂) (hp : g ≫ p = gp) (hq : g ≫ q = gq)
    {A : X₁.Modules} {B : X₂.Modules}
    (L : Marked.freeModuleSheaf X₁ 1 ⟶ A) (K : Marked.freeModuleSheaf X₂ 1 ⟶ B)
    (G : (Scheme.Modules.pullback p).obj A ⟶ (Scheme.Modules.pullback q).obj B)
    (testG : (Scheme.Modules.pullback gp).obj A ⟶ (Scheme.Modules.pullback gq).obj B)
    (test : testG = ((Scheme.Modules.pullbackComp g p ≪≫ Scheme.Modules.pullbackCongr hp).app A).inv ≫
      (Scheme.Modules.pullback g).map G ≫
      ((Scheme.Modules.pullbackComp g q ≪≫ Scheme.Modules.pullbackCongr hq).app B).hom)
    (geometric : (Scheme.Modules.pullback p).map L ≫ G =
      (freeModuleSheafPullbackIso p 1 ≪≫ (freeModuleSheafPullbackIso q 1).symm).hom ≫
        (Scheme.Modules.pullback q).map K) :
    (Scheme.Modules.pullback gp).map L ≫ testG =
      (freeModuleSheafPullbackIso gp 1 ≪≫ (freeModuleSheafPullbackIso gq 1).symm).hom ≫
        (Scheme.Modules.pullback gq).map K := by
  let left := (Scheme.Modules.pullback gp).map L
  let right := (Scheme.Modules.pullback gq).map K
  let G' := ((Scheme.Modules.pullbackComp g p ≪≫ Scheme.Modules.pullbackCongr hp).app A).inv ≫
    (Scheme.Modules.pullback g).map G ≫
    ((Scheme.Modules.pullbackComp g q ≪≫ Scheme.Modules.pullbackCongr hq).app B).hom
  let H := (freeModuleSheafPullbackIso p 1 ≪≫ (freeModuleSheafPullbackIso q 1).symm).hom
  let H' := ((Scheme.Modules.pullbackComp g p ≪≫ Scheme.Modules.pullbackCongr hp).app
      (Marked.freeModuleSheaf X₁ 1)).inv ≫ (Scheme.Modules.pullback g).map H ≫
    ((Scheme.Modules.pullbackComp g q ≪≫ Scheme.Modules.pullbackCongr hq).app
      (Marked.freeModuleSheaf X₂ 1)).hom
  let standard := (freeModuleSheafPullbackIso gp 1 ≪≫ (freeModuleSheafPullbackIso gq 1).symm).hom
  have targetComparison : testG = G' := test
  have sourceComparison : H' = standard := freeParameterTransition_along p q g gp gq hp hq
  have square : left ≫ G' = H' ≫ right :=
    modulePullbackSquare_along p q g gp gq hp hq L K H G geometric
  calc
    _ = left ≫ G' := congrArg (fun h => left ≫ h) targetComparison
    _ = H' ≫ right := square
    _ = _ := congrArg (fun h => h ≫ right) sourceComparison

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
