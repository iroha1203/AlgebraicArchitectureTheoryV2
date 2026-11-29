import Formal.SHIGURE.Part2.Schemes.DescentComparisons
import Formal.SHIGURE.Part2.Schemes.ComposedModulePullback

/-! # The canonical comparison after forgetting quasi-coherence -/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite Scheme.Modules

noncomputable section

universe u

/-- The canonical descent comparison is preserved by any ordinary fiber
functor, before any concrete module pullback is substituted. -/
private theorem canonicalComparison_map {C : Type*} [Category C]
    {G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    {ι : Type*} {X T : C} {U : ι → C} {f : ∀ i, U i ⟶ X}
    (M : G.obj (.mk (op X))) (c : T ⟶ X) {i j : ι}
    (a : T ⟶ U i) (b : T ⟶ U j) (ha : a ≫ f i = c) (hb : b ≫ f j = c)
    {D : Type*} [Category D] (H : G.obj (.mk (op T)) ⥤ D) :
    H.map (((G.toDescentData f).obj M).hom c a b ha hb) =
      H.map ((G.mapComp' (f i).op.toLoc a.op.toLoc c.op.toLoc
        (congrArg (fun g => g.op.toLoc) ha)).inv.toNatTrans.app M) ≫
      H.map ((G.mapComp' (f j).op.toLoc b.op.toLoc c.op.toLoc
        (congrArg (fun g => g.op.toLoc) hb)).hom.toNatTrans.app M) := by
  change H.map ((DescentData.ofObj (F := G) (f := f) M).hom c a b ha hb) = _
  simp only [DescentData.ofObj_hom, Functor.map_comp]

/-- Forgetting quasi-coherence reads the canonical descent comparison as the
two original native pullback-composition comparisons. -/
theorem canonicalComparison_forget {X T : Scheme.{u}} {ι : Type*}
    (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X)
    (M : quasiCoherentModulesPseudofunctor.obj (.mk (op X)))
    (c : T ⟶ X) {i j : ι} (a : T ⟶ U i) (b : T ⟶ U j)
    (ha : a ≫ f i = c) (hb : b ≫ f j = c) :
    (((quasiCoherentModulesPseudofunctor.toDescentData f).obj M).hom c a b ha hb).hom =
      ((Scheme.Modules.pullbackComp a (f i)).hom.app M.obj ≫
        (Scheme.Modules.pullbackCongr ha).hom.app M.obj) ≫
      ((Scheme.Modules.pullbackCongr hb.symm).hom.app M.obj ≫
        (Scheme.Modules.pullbackComp b (f j)).inv.app M.obj) := by
  exact (canonicalComparison_map (G := quasiCoherentModulesPseudofunctor) (f := f)
    M c a b ha hb (quasiCoherentModulesProperty.prop (.mk (op T))).ι).trans (congrArg₂ (· ≫ ·)
    (quasiCoherentMapComp'_inv a (f i) c ha M)
    (quasiCoherentMapComp'_hom b (f j) c hb M))

section OriginalComparison

variable {S U T : Scheme.{u}} (a : U ⟶ S) (r s : T ⟶ U) (base : T ⟶ S)
  (hr : r ≫ a = base) (hs : s ≫ a = base) (M : quasiCoherentModulesPseudofunctor.obj (.mk (op S)))

/-- The canonical singleton comparison is the composition of the two actual
inverse-image comparisons over the shared base map. -/
theorem singletonCanonicalComparison_forget :
    (quasiCoherentModulesProperty.prop (.mk (op T))).ι.map
      (((quasiCoherentModulesPseudofunctor.toDescentData (fun _ : Unit => a)).obj M).hom base (i₁ := ()) (i₂ := ()) r s hr hs) =
    ((pullbackComp r a).hom.app M.obj ≫ (pullbackCongr hr).hom.app M.obj) ≫
      ((pullbackCongr hs.symm).hom.app M.obj ≫ (pullbackComp s a).inv.app M.obj) := by
  exact canonicalComparison_forget (fun _ : Unit => U) (fun _ => a) M base
    (i := ()) (j := ()) r s hr hs

end OriginalComparison

private theorem pullbackCongr_chain {S T : Scheme.{u}}
    {a b c d k : T ⟶ S} (h₁ : a = b) (h₂ : b = c) (h₃ : c = d)
    (g₁ : a = k) (g₂ : k = d) (M : S.Modules) :
    (pullbackCongr h₁).hom.app M ≫ (pullbackCongr h₂).hom.app M ≫ (pullbackCongr h₃).hom.app M =
      (pullbackCongr g₁).hom.app M ≫ (pullbackCongr g₂).hom.app M := by
  cases h₁
  cases h₂
  cases h₃
  cases g₁
  exact Category.id_comp _

/-- Inserts the middle factorization between the two outer comparison maps in the singleton descent
calculation. -/
private theorem comparison_factors {C : Type*} [Category C] {A B C₁ D E F G : C}
    (a : A ⟶ B) (l : B ⟶ C₁) (r : C₁ ⟶ D) (z : D ⟶ E)
    (u : B ⟶ F) (v : F ⟶ G) (w : G ⟶ D)
    (front : A ⟶ F) (back : G ⟶ E)
    (h : u ≫ v ≫ w = l ≫ r) (hf : front = a ≫ u) (hb : back = w ≫ z) :
    (a ≫ l) ≫ (r ≫ z) = front ≫ v ≫ back := by
  subst front
  subst back
  simpa only [Category.assoc] using congrArg (fun k => a ≫ k ≫ z) h.symm

/-- Compare the two canonical restrictions through chosen representatives
of the two equal composites on the test scheme. -/
theorem singletonCanonicalComparison_along
    {S U T : Scheme.{u}} (a : U ⟶ S) (r s : T ⟶ U)
    (b₀ b₁ b : T ⟶ S) (hr : r ≫ a = b) (hs : s ≫ a = b)
    (h₀ : r ≫ a = b₀) (h₁ : s ≫ a = b₁) (equal : b₀ = b₁)
    (M : quasiCoherentModulesPseudofunctor.obj (.mk (op S))) :
    (quasiCoherentModulesProperty.prop (.mk (op T))).ι.map
      (((quasiCoherentModulesPseudofunctor.toDescentData (fun _ : Unit => a)).obj M).hom b
        (i₁ := ()) (i₂ := ()) r s hr hs) =
    (pullbackCompositionFor a r b₀ h₀).hom.app M.obj ≫
      (pullbackCongr equal).hom.app M.obj ≫ (pullbackCompositionFor a s b₁ h₁).inv.app M.obj := by
  refine (singletonCanonicalComparison_forget a r s b hr hs M).trans ?_
  exact comparison_factors _ _ _ _ _ _ _ _ _
    (pullbackCongr_chain h₀ equal h₁.symm hr hs.symm M.obj)
    (pullbackCompositionFor_hom_app a r b₀ h₀ M.obj)
    (pullbackCompositionFor_inv_app a s b₁ h₁ M.obj)


end

end SHIGURE.SchemeDescent
