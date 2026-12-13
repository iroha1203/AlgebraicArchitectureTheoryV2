import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterFreeComposition

/-! # The free parameter source on geometric overlaps and their tests -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory SchemeDescent
open RealizationFamilies

/-- Use both commuting frame squares to transport the Proposition 7.9 free line transition to
further tests. -/
private theorem frameTransition_through {C : Type*} [Category* C]
    {A B A' B' U V : C} (a : A ≅ U) (b : B ≅ U) (c : U ≅ V)
    (e : A ≅ A') (f : B ≅ B') (a' : A' ≅ V) (b' : B' ≅ V)
    (left : a.hom ≫ c.hom = e.hom ≫ a'.hom)
    (right : b.hom ≫ c.hom = f.hom ≫ b'.hom) :
    e.inv ≫ a.hom ≫ b.inv ≫ f.hom = a'.hom ≫ b'.inv := by
  apply (cancel_mono b'.hom).1
  calc
    _ = e.inv ≫ a.hom ≫ b.inv ≫ (f.hom ≫ b'.hom) := by simp only [Category.assoc]
    _ = e.inv ≫ (a.hom ≫ c.hom) := by rw [← right, Iso.inv_hom_id_assoc]
    _ = _ := by rw [left]; simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The standard free source transition agrees with its pulled comparison
on every test, including both originally specified factorization proofs. -/
theorem freeParameterTransition_along {X₁ X₂ Y Z : Scheme.{u}}
    (p : Y ⟶ X₁) (q : Y ⟶ X₂) (g : Z ⟶ Y) (gp : Z ⟶ X₁) (gq : Z ⟶ X₂)
    (hp : g ≫ p = gp) (hq : g ≫ q = gq) :
    ((Scheme.Modules.pullbackComp g p ≪≫ Scheme.Modules.pullbackCongr hp).app
        (Marked.freeModuleSheaf X₁ 1)).inv ≫
      (Scheme.Modules.pullback g).map ((freeModuleSheafPullbackIso p 1 ≪≫
        (freeModuleSheafPullbackIso q 1).symm).hom) ≫
      ((Scheme.Modules.pullbackComp g q ≪≫ Scheme.Modules.pullbackCongr hq).app
        (Marked.freeModuleSheaf X₂ 1)).hom =
      (freeModuleSheafPullbackIso gp 1 ≪≫ (freeModuleSheafPullbackIso gq 1).symm).hom := by
  let A := Marked.freeModuleSheaf X₁ 1
  let B := Marked.freeModuleSheaf X₂ 1
  let a := freeModuleSheafPullbackIso p 1
  let b := freeModuleSheafPullbackIso q 1
  let e := moduleCompositionIso p g gp hp A
  let f := moduleCompositionIso q g gq hq B
  let af := (Scheme.Modules.pullback g).mapIso a
  let bf := (Scheme.Modules.pullback g).mapIso b
  let a' := freeModuleSheafPullbackIso gp 1
  let b' := freeModuleSheafPullbackIso gq 1
  let c := freeModuleSheafPullbackIso g 1
  have left : af.hom ≫ c.hom = e.hom ≫ a'.hom := freeSourceComposition p g gp hp 1
  have right : bf.hom ≫ c.hom = f.hom ≫ b'.hom := freeSourceComposition q g gq hq 1
  have mapped : (Scheme.Modules.pullback g).map (a ≪≫ b.symm).hom = af.hom ≫ bf.inv :=
    (Scheme.Modules.pullback g).map_comp a.hom b.inv
  change e.inv ≫ (Scheme.Modules.pullback g).map (a ≪≫ b.symm).hom ≫ f.hom = a'.hom ≫ b'.inv
  exact (congrArg (fun h => e.inv ≫ h ≫ f.hom) mapped).trans
    (frameTransition_through af bf c e f a' b' left right)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
