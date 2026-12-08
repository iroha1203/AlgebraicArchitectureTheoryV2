import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterFreeCanonical

/-! # The original rank-one map into a module descent datum -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

/-- The source of the parameter is the standard rank-one free sheaf with
its existing quasi-coherence proof. -/
abbrev parameterFreeQC (X : Scheme.{u}) :
    quasiCoherentModulesPseudofunctor.obj (.mk (op X)) :=
  ⟨Marked.freeModuleSheaf X 1, freeModuleSheaf_quasiCoherent X 1⟩

/-- The local parameter commutes with the actual target datum transitions
and the standard free line comparison on every prescribed test. -/
abbrev ParameterDatumCompatible {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (C : FppfModuleDescentData cover)
    (p : ∀ r, Marked.freeModuleSheaf (cover.X r) 1 ⟶ (C.obj r).obj) :=
  ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {r l : cover.I₀}
    (a : Y ⟶ cover.X r) (b : Y ⟶ cover.X l) (ha : a ≫ cover.f r = q) (hb : b ≫ cover.f l = q),
    (Scheme.Modules.pullback a).map (p r) ≫ (C.hom q a b ha hb).hom =
      (freeModuleSheafPullbackIso a 1 ≪≫ (freeModuleSheafPullbackIso b 1).symm).hom ≫
        (Scheme.Modules.pullback b).map (p l)

private theorem sourceFrame_square {C : Type*} [Category C]
    {A A' U U' B B' : C}
    (a : U ⟶ A) (b : U' ⟶ A') (p : A ⟶ B) (q : A' ⟶ B')
    (c : B ⟶ B') (τ : A ⟶ A') (σ : U ⟶ U')
    (source : a ≫ τ = σ ≫ b) (square : p ≫ c = τ ≫ q) :
    (a ≫ p) ≫ c = σ ≫ b ≫ q := by
  calc
    _ = a ≫ (p ≫ c) := Category.assoc _ _ _
    _ = a ≫ (τ ≫ q) := congrArg (fun h => a ≫ h) square
    _ = (a ≫ τ) ≫ q := (Category.assoc _ _ _).symm
    _ = (σ ≫ b) ≫ q := congrArg (fun h => h ≫ q) source
    _ = _ := Category.assoc _ _ _

/-- Normalize the source parameter in its standard free-line frame
before imposing the morphism condition in the QC category. -/
abbrev normalizedFreeParameterComponent {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (C : FppfModuleDescentData cover)
    (p : ∀ r, Marked.freeModuleSheaf (cover.X r) 1 ⟶ (C.obj r).obj) (r : cover.I₀) :
    (Scheme.Modules.pullback (cover.f r)).obj (Marked.freeModuleSheaf X 1) ⟶ (C.obj r).obj :=
  (freeModuleSheafPullbackIso (cover.f r) 1).hom ≫ p r

/-- The normalized source component commutes with the complete target
transition on the same arbitrary test. -/
theorem normalizedFreeParameterComponent_comm {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (C : FppfModuleDescentData cover)
    (p : ∀ r, Marked.freeModuleSheaf (cover.X r) 1 ⟶ (C.obj r).obj)
    (compatible : ParameterDatumCompatible cover C p)
    (q : Y ⟶ X) {r l : cover.I₀} (a : Y ⟶ cover.X r) (b : Y ⟶ cover.X l)
    (ha : a ≫ cover.f r = q) (hb : b ≫ cover.f l = q) :
    (Scheme.Modules.pullback a).map (normalizedFreeParameterComponent cover C p r) ≫
        (C.hom q a b ha hb).hom =
      canonicalModuleTransition cover (Marked.freeModuleSheaf X 1)
        (freeModuleSheaf_quasiCoherent X 1) q a b ha hb ≫
          (Scheme.Modules.pullback b).map (normalizedFreeParameterComponent cover C p l) := by
  let e := freeModuleSheafPullbackIso (cover.f r) 1
  let f := freeModuleSheafPullbackIso (cover.f l) 1
  let can := canonicalModuleTransition cover (Marked.freeModuleSheaf X 1)
    (freeModuleSheaf_quasiCoherent X 1) q a b ha hb
  let g := Scheme.Modules.pullback a
  let h := Scheme.Modules.pullback b
  let dst := (C.hom q a b ha hb).hom
  let src := (freeModuleSheafPullbackIso a 1 ≪≫ (freeModuleSheafPullbackIso b 1).symm).hom
  have he : g.map e.hom ≫ src = can ≫ h.map f.hom :=
    freeParameterCanonical_comm cover q a b ha hb
  have hp : g.map (p r) ≫ dst = src ≫ h.map (p l) := compatible q a b ha hb
  have hs := sourceFrame_square (g.map e.hom) (h.map f.hom) (g.map (p r)) (h.map (p l))
    dst src can he hp
  simpa only [normalizedFreeParameterComponent, Functor.map_comp, Category.assoc] using hs

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
