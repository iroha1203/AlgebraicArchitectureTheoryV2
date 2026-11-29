import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualDescent

/-! # Flat monicity of the actual descended source map

If every original component map stays monic under flat pullback, then the
actual descended map has the same property. The proof uses the original
pulled-back descent data and the effective-descent source comparison.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite
universe u

section Component
variable {C : Type*} [Category C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
  {X : C} {ι : Type*} {U : ι → C} {f : ∀ i, U i ⟶ X}

/-- An isomorphism of genuine descent data is an isomorphism on each original component. -/
private def descentComponentIso {D E : F.DescentData f} (e : D ≅ E) (i : ι) :
    D.obj i ≅ E.obj i where
  hom := e.hom.hom i
  inv := e.inv.hom i
  hom_inv_id := congrArg (fun d => d.hom i) e.hom_inv_id
  inv_hom_id := congrArg (fun d => d.hom i) e.inv_hom_id

/-- Postcomposing a monic component with a descent isomorphism preserves its monicity. -/
private theorem descentComponent_comp_iso_mono {D E G : F.DescentData f}
    (d : D ⟶ E) (e : E ≅ G) (i : ι) [Mono (d.hom i)] :
    Mono ((d ≫ e.hom).hom i) := by
  change Mono (d.hom i ≫ (descentComponentIso e i).hom)
  infer_instance

end Component

/-- The full descended source map remains monic under every flat scheme pullback
when each original component map has that same flat-pullback property. -/
theorem descendedModuleSourceMap_flat_pullback_mono {X : Scheme.{u}}
    (cover : FppfCover.{u,u} X) (D : FppfModuleDescentData cover)
    (N : quasiCoherentModulesPseudofunctor.obj (.mk (op X)))
    (d : D ⟶ (fppfModuleComparison cover).obj N)
    (componentMono : ∀ (i : cover.I₀) {Z : Scheme.{u}} (g : Z ⟶ cover.X i),
      Flat g → Mono ((quasiCoherentModulesPseudofunctor.map g.op.toLoc).toFunctor.map
        (d.hom i)))
    {Y : Scheme.{u}} (f : Y ⟶ X) [Flat f] :
    Mono ((quasiCoherentModulesPseudofunctor.map f.op.toLoc).toFunctor.map
      (descendedModuleSourceMap cover D N d)) := by
  have monoComponent (i : (cover.pullback₁ f).I₀) :
      Mono (((fppfDescentBaseChange cover f).map d ≫
        (fppfComparisonBaseChange cover f).hom.app N).hom i) := by
    have hg : Flat (cover.pullbackHom f i) := by
      dsimp only [Scheme.Cover.pullbackHom]
      infer_instance
    haveI : Mono (((fppfDescentBaseChange cover f).map d).hom i) :=
      componentMono i (cover.pullbackHom f i) hg
    exact descentComponent_comp_iso_mono ((fppfDescentBaseChange cover f).map d)
      ((fppfComparisonBaseChange cover f).app N) i
  haveI := descendedModuleSourceMap_mono (cover.pullback₁ f)
    ((fppfDescentBaseChange cover f).obj D)
    ((quasiCoherentModulesPseudofunctor.map f.op.toLoc).toFunctor.obj N)
    ((fppfDescentBaseChange cover f).map d ≫
      (fppfComparisonBaseChange cover f).hom.app N) monoComponent
  rewrite [← descendedModuleSourceMap_baseChange cover D N d f]
  infer_instance

end SHIGURE.SchemeDescent
