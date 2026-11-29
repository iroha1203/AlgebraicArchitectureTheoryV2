import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAffine
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityCore
import Formal.SHIGURE.Part2.Schemes.Effective.FppfStack
import Formal.SHIGURE.Part2.Schemes.FppfDescentBaseChange

/-! # Descent of residual source modules and their morphisms

Implementation notes: effective descent is applied to the original local
source modules and their morphism into the ambient symmetric algebra. The
source is not replaced by the image of this morphism. This is the module
descent step of Theorem 6.10(iii), before imposing monicity on flat tests.

The helpers use mathlib's actual quasi-coherent-module descent data. Their
base-change comparison is induced by the counits of effective descent and
the original pullback comparison, without an injectivity hypothesis.
-/

noncomputable section

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite

universe u

/-- The pseudofunctor assigning quasi-coherent modules to schemes and
pullback functors to scheme morphisms. -/
private abbrev QC := quasiCoherentModulesPseudofunctor.{u}

section AbstractMorphism

variable {C D : Type*} [Category C] [Category D]
  (F : C ⥤ D) [F.Full] {M V : C} {d₀ : D}

/-- Full faithfulness constructs the source morphism from its actual
comparison. This small constructor is kept abstract in the sheaf application. -/
private def sourceMorphismFromComparison (e : F.obj M ≅ d₀) (d : d₀ ⟶ F.obj V) : M ⟶ V :=
  F.preimage (e.hom ≫ d)

/-- The abstract source morphism recovers the original restriction map. -/
private theorem map_sourceMorphismFromComparison (e : F.obj M ≅ d₀) (d : d₀ ⟶ F.obj V) :
    F.map (sourceMorphismFromComparison F e d) = e.hom ≫ d :=
  F.map_preimage _

attribute [irreducible] sourceMorphismFromComparison

end AbstractMorphism

section AbstractComparison

variable {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']
  (F : C ⥤ D) (G : C' ⥤ D') (P : D ⥤ D') (H : C ⥤ C')
  [G.Full] [G.Faithful] (α : F ⋙ P ≅ H ⋙ G)
  {M : C} {N : C'} {d₀ : D}
  (e : F.obj M ≅ d₀) (e' : G.obj N ≅ P.obj d₀)

/-- Abstract descent comparison, before specializing to sheaf pullback.
Keeping the functors arbitrary prevents unfolding their large concrete data. -/
private def sourceComparisonFromIsos : H.obj M ≅ N :=
  G.preimageIso (α.symm.app M ≪≫ P.mapIso e ≪≫ e'.symm)

/-- The comparison has the original three-factor image. This abstract
calculation is reused by the actual source pullback comparison. -/
private theorem map_sourceComparisonFromIsos :
    G.map (sourceComparisonFromIsos F G P H α e e').hom =
      α.inv.app M ≫ P.map e.hom ≫ e'.inv := by
  simp only [sourceComparisonFromIsos, Functor.preimageIso_hom,
    Functor.map_preimage, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom]

attribute [irreducible] sourceComparisonFromIsos

/-- Descent of a morphism commutes with a comparison of the source data.
Only the two genuine restriction formulas enter this diagram calculation. -/
private theorem sourceComparisonFromIsos_square {V : C}
    (d : d₀ ⟶ F.obj V) (m : M ⟶ V) (m' : N ⟶ H.obj V)
    (hm : F.map m = e.hom ≫ d)
    (hm' : G.map m' = e'.hom ≫ P.map d ≫ α.hom.app V) :
    (sourceComparisonFromIsos F G P H α e e').hom ≫ m' = H.map m := by
  apply G.map_injective
  rw [G.map_comp, map_sourceComparisonFromIsos, hm']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← P.map_comp_assoc, ← hm]
  have naturality : G.map (H.map m) ≫ α.inv.app V = α.inv.app M ≫ P.map (F.map m) :=
    α.inv.naturality m
  rw [← Category.assoc, ← naturality]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

/-- The comparison square for the constructed source morphisms is proved
before inserting any concrete pullback or effective-descent expressions. -/
private theorem sourceComparisonFromIsos_morphism_square [F.Full] {V : C}
    (d : d₀ ⟶ F.obj V) :
    (sourceComparisonFromIsos F G P H α e e').hom ≫
      sourceMorphismFromComparison G e' (P.map d ≫ α.hom.app V) =
        H.map (sourceMorphismFromComparison F e d) :=
  sourceComparisonFromIsos_square F G P H α e e' d _ _
    (map_sourceMorphismFromComparison F e d)
    (map_sourceMorphismFromComparison G e' (P.map d ≫ α.hom.app V))

end AbstractComparison

variable {X Y : Scheme.{u}} (cover : FppfCover.{u,u} X)

/-- The source module is obtained by effective descent from the actual
local source modules, rather than from their images in an ambient module. -/
def descendedModuleSource (D : FppfModuleDescentData cover) : QC.obj (.mk (op X)) := by
  letI := fppfModuleComparison_isEquivalence cover
  exact (fppfModuleComparison cover).objPreimage D

/-- The descended source recovers its original modules and overlap maps on
the specified fppf cover, by the counit of effective descent. -/
def descendedModuleSourceComparison (D : FppfModuleDescentData cover) :
    (fppfModuleComparison cover).obj (descendedModuleSource cover D) ≅ D := by
  letI := fppfModuleComparison_isEquivalence cover
  exact (fppfModuleComparison cover).objObjPreimageIso D

attribute [irreducible] descendedModuleSource

/-- Descend a genuine morphism from the local sources to the restriction of
a global quasi-coherent module. No monicity is required for this construction. -/
def descendedModuleSourceMap (D : FppfModuleDescentData cover)
    (N : QC.obj (.mk (op X))) (d : D ⟶ (fppfModuleComparison cover).obj N) :
    descendedModuleSource cover D ⟶ N := by
  letI := fppfModuleComparison_isEquivalence cover
  exact sourceMorphismFromComparison (fppfModuleComparison cover)
    (descendedModuleSourceComparison cover D) d

/-- The actual descended morphism is the given original morphism after
restriction to the fppf cover and the source's constructed comparison. -/
theorem map_descendedModuleSourceMap (D : FppfModuleDescentData cover)
    (N : QC.obj (.mk (op X))) (d : D ⟶ (fppfModuleComparison cover).obj N) :
    (fppfModuleComparison cover).map (descendedModuleSourceMap cover D N d) =
      (descendedModuleSourceComparison cover D).hom ≫ d := by
  letI := fppfModuleComparison_isEquivalence cover
  exact map_sourceMorphismFromComparison (fppfModuleComparison cover)
    (descendedModuleSourceComparison cover D) d

/-- A local source map agrees with the original inclusion on each actual
cover component. The statement concerns the full source, not its image. -/
theorem descendedModuleSourceMap_component (D : FppfModuleDescentData cover)
    (N : QC.obj (.mk (op X))) (d : D ⟶ (fppfModuleComparison cover).obj N)
    (i : cover.I₀) :
    (QC.map (cover.f i).op.toLoc).toFunctor.map (descendedModuleSourceMap cover D N d) =
      (descendedModuleSourceComparison cover D).hom.hom i ≫ d.hom i :=
  congrArg (fun m => m.hom i) (map_descendedModuleSourceMap cover D N d)

/-- Equality of source morphisms can be checked on the original fppf
components, using faithful descent of all quasi-coherent-module maps. -/
theorem descendedModuleSourceMap_unique (D : FppfModuleDescentData cover)
    (N : QC.obj (.mk (op X))) (d : D ⟶ (fppfModuleComparison cover).obj N)
    (m : descendedModuleSource cover D ⟶ N)
    (hm : ∀ i, (QC.map (cover.f i).op.toLoc).toFunctor.map m =
      (descendedModuleSourceComparison cover D).hom.hom i ≫ d.hom i) :
    m = descendedModuleSourceMap cover D N d := by
  letI := fppfModuleComparison_isEquivalence cover
  apply (fppfModuleComparison cover).map_injective
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  exact (hm i).trans (descendedModuleSourceMap_component cover D N d i).symm

/-- Componentwise monicity makes a map of genuine descent data mono. This
is the flat-site step; no finiteness assumption is made on the cover. -/
theorem descentMap_mono_of_components {D E : FppfModuleDescentData cover} (d : D ⟶ E)
    (mono : ∀ i, Mono (d.hom i)) : Mono d := by
  constructor
  intro Z f g h
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  letI := mono i
  exact (cancel_mono (d.hom i)).mp (congrArg (fun m => m.hom i) h)

/-- If the original local inclusions are mono, the descended map is mono.
For a nonflat pullback this hypothesis is not imposed or inferred. -/
theorem descendedModuleSourceMap_mono (D : FppfModuleDescentData cover)
    (N : QC.obj (.mk (op X))) (d : D ⟶ (fppfModuleComparison cover).obj N)
    (mono : ∀ i, Mono (d.hom i)) : Mono (descendedModuleSourceMap cover D N d) := by
  letI := fppfModuleComparison_isEquivalence cover
  letI : Mono d := descentMap_mono_of_components cover d mono
  haveI : Mono ((fppfModuleComparison cover).map (descendedModuleSourceMap cover D N d)) := by
    rw [map_descendedModuleSourceMap]
    infer_instance
  exact Functor.mono_of_mono_map (fppfModuleComparison cover) (by infer_instance)

/-- Under an arbitrary test map, the full source pulls back to the descent
of the pulled-back local sources. This is a genuine module isomorphism and
does not use monicity of any inclusion. -/
def descendedModuleSourceBaseChangeIso (D : FppfModuleDescentData cover) (f : Y ⟶ X) :
    (QC.map f.op.toLoc).toFunctor.obj (descendedModuleSource cover D) ≅
      descendedModuleSource (cover.pullback₁ f) ((fppfDescentBaseChange cover f).obj D) := by
  letI := fppfModuleComparison_isEquivalence (cover.pullback₁ f)
  exact sourceComparisonFromIsos (fppfModuleComparison cover)
    (fppfModuleComparison (cover.pullback₁ f)) (fppfDescentBaseChange cover f)
    (QC.map f.op.toLoc).toFunctor (fppfComparisonBaseChange cover f)
    (descendedModuleSourceComparison cover D)
    (descendedModuleSourceComparison (cover.pullback₁ f) ((fppfDescentBaseChange cover f).obj D))

/-- The image of the source comparison is its explicit composite on the
actual pulled-back fppf cover, with both effective-descent counits retained. -/
theorem map_descendedModuleSourceBaseChangeIso
    (D : FppfModuleDescentData cover) (f : Y ⟶ X) :
    (fppfModuleComparison (cover.pullback₁ f)).map
      (descendedModuleSourceBaseChangeIso cover D f).hom =
        (fppfComparisonBaseChange cover f).inv.app (descendedModuleSource cover D) ≫
          (fppfDescentBaseChange cover f).map (descendedModuleSourceComparison cover D).hom ≫
            (descendedModuleSourceComparison (cover.pullback₁ f)
              ((fppfDescentBaseChange cover f).obj D)).inv := by
  letI := fppfModuleComparison_isEquivalence (cover.pullback₁ f)
  exact map_sourceComparisonFromIsos (fppfModuleComparison cover)
    (fppfModuleComparison (cover.pullback₁ f)) (fppfDescentBaseChange cover f)
    (QC.map f.op.toLoc).toFunctor (fppfComparisonBaseChange cover f)
    (descendedModuleSourceComparison cover D)
    (descendedModuleSourceComparison (cover.pullback₁ f) ((fppfDescentBaseChange cover f).obj D))

/-- The descended source morphism is compatible with arbitrary pullback.
The square keeps the complete source module even when the pulled-back map
has a kernel, as required by Theorem 6.10(iii). -/
theorem descendedModuleSourceMap_baseChange (D : FppfModuleDescentData cover)
    (N : QC.obj (.mk (op X))) (d : D ⟶ (fppfModuleComparison cover).obj N)
    (f : Y ⟶ X) :
    (descendedModuleSourceBaseChangeIso cover D f).hom ≫
      descendedModuleSourceMap (cover.pullback₁ f) ((fppfDescentBaseChange cover f).obj D)
        ((QC.map f.op.toLoc).toFunctor.obj N)
        ((fppfDescentBaseChange cover f).map d ≫ (fppfComparisonBaseChange cover f).hom.app N) =
      (QC.map f.op.toLoc).toFunctor.map (descendedModuleSourceMap cover D N d) := by
  letI := fppfModuleComparison_isEquivalence cover
  letI := fppfModuleComparison_isEquivalence (cover.pullback₁ f)
  exact sourceComparisonFromIsos_morphism_square (fppfModuleComparison cover)
    (fppfModuleComparison (cover.pullback₁ f)) (fppfDescentBaseChange cover f)
    (QC.map f.op.toLoc).toFunctor (fppfComparisonBaseChange cover f)
    (descendedModuleSourceComparison cover D)
    (descendedModuleSourceComparison (cover.pullback₁ f) ((fppfDescentBaseChange cover f).obj D))
    d

end SHIGURE.SchemeDescent
