import Formal.SHIGURE.Part2.Schemes.AffineModuleEpimorphisms
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterFreeComposition

/-! # The canonical descent comparison of the free parameter line -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory SchemeDescent
open RealizationFamilies

/-- Use the two frame factorizations through one test to identify the canonical Proposition 7.9 line
transition. -/
private theorem frameTransition_canonical {C : Type*} [Category* C]
    {A B A' B' U V : C} (a : A ≅ U) (b : B ≅ U) (c : V ≅ U)
    (e : A' ≅ V) (f : B' ≅ V) (p : A' ⟶ A) (q : B' ⟶ B)
    (left : p ≫ a.hom = e.hom ≫ c.hom) (right : q ≫ b.hom = f.hom ≫ c.hom) :
    p ≫ (a ≪≫ b.symm).hom = (e.hom ≫ f.inv) ≫ q := by
  apply (cancel_mono b.hom).1
  calc
    _ = p ≫ a.hom := by
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = e.hom ≫ c.hom := left
    _ = _ := by
      simp only [Category.assoc]
      rw [right, Iso.inv_hom_id_assoc]

/-- The source line given by the original standard free sheaf respects its
canonical descent transitions in the free frames on each cover member. -/
theorem freeParameterCanonical_comm {X Y : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (q : Y ⟶ X) {r l : cover.I₀}
    (p : Y ⟶ cover.X r) (t : Y ⟶ cover.X l) (hp : p ≫ cover.f r = q) (ht : t ≫ cover.f l = q) :
    (Scheme.Modules.pullback p).map (freeModuleSheafPullbackIso (cover.f r) 1).hom ≫
        (freeModuleSheafPullbackIso p 1 ≪≫ (freeModuleSheafPullbackIso t 1).symm).hom =
      canonicalModuleTransition cover (Marked.freeModuleSheaf X 1)
        (freeModuleSheaf_quasiCoherent X 1) q p t hp ht ≫
        (Scheme.Modules.pullback t).map (freeModuleSheafPullbackIso (cover.f l) 1).hom := by
  let a := freeModuleSheafPullbackIso p 1
  let b := freeModuleSheafPullbackIso t 1
  let M := Marked.freeModuleSheaf X 1
  let e := moduleCompositionIso (cover.f r) p q hp M
  let f := moduleCompositionIso (cover.f l) t q ht M
  let qframe := freeModuleSheafPullbackIso q 1
  let left := (Scheme.Modules.pullback p).map (freeModuleSheafPullbackIso (cover.f r) 1).hom
  let right := (Scheme.Modules.pullback t).map (freeModuleSheafPullbackIso (cover.f l) 1).hom
  have ha : left ≫ a.hom = e.hom ≫ qframe.hom := freeSourceComposition (cover.f r) p q hp 1
  have hb : right ≫ b.hom = f.hom ≫ qframe.hom := freeSourceComposition (cover.f l) t q ht 1
  have comparison : canonicalModuleTransition cover M (freeModuleSheaf_quasiCoherent X 1)
      q p t hp ht = e.hom ≫ f.inv :=
    canonicalModuleTransition_eq_composition cover M (freeModuleSheaf_quasiCoherent X 1) q p t hp ht
  exact (frameTransition_canonical a b qframe e f left right ha hb).trans
    (congrArg (fun h => h ≫ right) comparison.symm)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
