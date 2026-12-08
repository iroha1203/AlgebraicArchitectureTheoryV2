import Formal.SHIGURE.Part2.Families.StructuredDescent

/-! # Descend an isomorphism between two canonical quasi-coherent carriers -/

universe u v

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

private theorem inverseModuleSquare {C : Type*} [Category C] {A B U V : C}
    (u : A ≅ B) (v : U ≅ V) (a : A ⟶ U) (b : B ⟶ V)
    (h : u.hom ≫ b = a ≫ v.hom) : u.inv ≫ a = b ≫ v.inv := by
  apply (cancel_epi u.hom).1
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun k => k ≫ v.inv) h.symm

/-- Compatible local isomorphisms between the two actual pullbacks yield
an isomorphism of the original modules with the prescribed local components. -/
theorem canonicalModuleIso_exists {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    {M N : X.Modules} (qcM : IsQuasiCoherentModule M) (qcN : IsQuasiCoherentModule N)
    (e : ∀ r, (Scheme.Modules.pullback (cover.f r)).obj M ≅
      (Scheme.Modules.pullback (cover.f r)).obj N)
    (comm : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {r l : cover.I₀}
      (a : Y ⟶ cover.X r) (b : Y ⟶ cover.X l)
      (ha : a ≫ cover.f r = q) (hb : b ≫ cover.f l = q),
      (Scheme.Modules.pullback a).map (e r).hom ≫ canonicalModuleTransition cover N qcN q a b ha hb =
        canonicalModuleTransition cover M qcM q a b ha hb ≫ (Scheme.Modules.pullback b).map (e l).hom) :
    ∃ f : M ≅ N, ∀ r, (Scheme.Modules.pullback (cover.f r)).mapIso f = e r := by
  obtain ⟨f, readF⟩ := exists_moduleMap_of_fppf_compatible cover qcM qcN (fun r => (e r).hom) comm
  obtain ⟨g, readG⟩ := exists_moduleMap_of_fppf_compatible cover qcN qcM (fun r => (e r).inv) (by
    intro Y q r l a b ha hb
    exact inverseModuleSquare ((Scheme.Modules.pullback a).mapIso (e r))
      ((Scheme.Modules.pullback b).mapIso (e l)) _ _ (comm q a b ha hb))
  have fg : f ≫ g = 𝟙 M := by
    apply quasiCoherentMap_eq_of_fppf cover qcM qcM
    intro r
    rw [CategoryTheory.Functor.map_comp, readF r, readG r, Iso.hom_inv_id]
    exact ((Scheme.Modules.pullback (cover.f r)).map_id M).symm
  have gf : g ≫ f = 𝟙 N := by
    apply quasiCoherentMap_eq_of_fppf cover qcN qcN
    intro r
    rw [CategoryTheory.Functor.map_comp, readG r, readF r, Iso.inv_hom_id]
    exact ((Scheme.Modules.pullback (cover.f r)).map_id N).symm
  refine ⟨⟨f, g, fg, gf⟩, fun r => ?_⟩
  exact Iso.ext (readF r)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
