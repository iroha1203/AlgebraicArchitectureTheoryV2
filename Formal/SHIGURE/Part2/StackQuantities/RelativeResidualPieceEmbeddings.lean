import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAmbient
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceOverlaps

/-! # Actual original-piece embeddings into the atlas ambient

The component maps are constructed from the original residual inclusions,
the native reconstruction isomorphisms, and original Cartesian transitions.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualPieceBaseGeometry
universe u

/-- The shared native inclusion square is carried into reconstructed ambient frames using
both frame compatibilities. -/
private theorem change_inclusion_frames {K : Type*} [Category* K]
    {A B C D N E E' W : K} (θ : A ⟶ B) (i : A ⟶ C) (j : B ⟶ D)
    (ci : C ⟶ N) (cj : D ⟶ N) (n : N ⟶ W)
    (a : C ⟶ E) (b : D ⟶ E') (f : E ⟶ W) (g : E' ⟶ W)
    (square : θ ≫ j ≫ cj = i ≫ ci)
    (hi : ci ≫ n = a ≫ f) (hj : cj ≫ n = b ≫ g) :
    θ ≫ (j ≫ b) ≫ g = (i ≫ a) ≫ f := by
  calc
    θ ≫ (j ≫ b) ≫ g = θ ≫ j ≫ (b ≫ g) := by simp only [Category.assoc]
    _ = θ ≫ j ≫ (cj ≫ n) := congrArg (θ ≫ j ≫ ·) hj.symm
    _ = (θ ≫ j ≫ cj) ≫ n := by simp only [Category.assoc]
    _ = (i ≫ ci) ≫ n := congrArg (· ≫ n) square
    _ = i ≫ (ci ≫ n) := Category.assoc _ _ _
    _ = i ≫ (a ≫ f) := congrArg (i ≫ ·) hi
    _ = (i ≫ a) ≫ f := (Category.assoc _ _ _).symm

/-- An underlying monomorphism remains monic when its objects and arrow are retained in the
full subcategory. -/
private theorem fullSubcategory_mono {K : Type*} [Category* K]
    (property : ObjectProperty K) {M N : property.FullSubcategory}
    (f : M ⟶ N) (mono : Mono f.hom) : Mono f := by
  letI : Mono f.hom := mono
  constructor
  intro Z a b h
  apply ObjectProperty.hom_ext
  apply (cancel_mono f.hom).1
  exact congrArg (fun t => t.hom) h

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The atlas ambient is the actual QC underlying module of the generated
symmetric algebra at the original atlas point. -/
def ambientOnAtlas : quasiCoherentModulesPseudofunctor.obj (.mk (op atlas.chart)) :=
  ⟨(residualAmbientFamily P valid atlas hA).module ⟨atlas.chart, atlas.point⟩,
    (residualAmbientFamily_properties P valid atlas hA).1 ⟨atlas.chart, atlas.point⟩⟩

/-- Each original component inclusion is transported into the pullback of
the actual atlas ambient by the original Cartesian transition. -/
def commonPieceAmbientMapNative (i : atlas.cover.I₀) :
    (commonPieceSource P valid atlas hA i).obj ⟶
      (Scheme.Modules.pullback (atlas.cover.f i)).obj (ambientOnAtlas P valid atlas hA).obj := by
  let E := residualAmbientFamily P valid atlas hA
  let Ti : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i)
  let ci : CommonSplittingChart B Ti := atlas.splitting i
  let di : CommonLawSplittingChart P Ti ci := atlas.lawSplitting i
  haveI : IsIso (E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i))) :=
    (residualAmbientFamily_properties P valid atlas hA).2.1 _
  change chartSource P valid atlas hA Ti ci di ⟶
    (Scheme.Modules.pullback (atlas.cover.f i)).obj (E.module ⟨atlas.chart, atlas.point⟩)
  exact chartInclusionToAmbient P valid atlas hA Ti ci di ≫
    (asIso (E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i)))).inv

/-- The component map is a morphism between the original QC objects. -/
def commonPieceAmbientMap (i : atlas.cover.I₀) :
    commonPieceSource P valid atlas hA i ⟶
      (quasiCoherentModulesPseudofunctor.map (atlas.cover.f i).op.toLoc).toFunctor.obj
        (ambientOnAtlas P valid atlas hA) :=
  ObjectProperty.homMk (commonPieceAmbientMapNative P valid atlas hA i)

/-- Forgetting the QC component map recovers its original native inclusion. -/
theorem commonPieceAmbientMap_hom (i : atlas.cover.I₀) :
    (commonPieceAmbientMap P valid atlas hA i).hom = commonPieceAmbientMapNative P valid atlas hA i := rfl

/-- The original component map is natively monic, through its actual
ideal inclusion and the two constructed ambient isomorphisms. -/
instance commonPieceAmbientMapNative_mono (i : atlas.cover.I₀) :
    Mono (commonPieceAmbientMapNative P valid atlas hA i) := by
  let E := residualAmbientFamily P valid atlas hA
  let Ti : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i)
  let ci : CommonSplittingChart B Ti := atlas.splitting i
  let di : CommonLawSplittingChart P Ti ci := atlas.lawSplitting i
  haveI : IsIso (E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i))) :=
    (residualAmbientFamily_properties P valid atlas hA).2.1 _
  haveI : Mono (chartInclusionToAmbient P valid atlas hA Ti ci di) :=
    chartInclusionToAmbient_mono P valid atlas hA Ti ci di
  change Mono (chartInclusionToAmbient P valid atlas hA Ti ci di ≫
    (asIso (E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i)))).inv)
  infer_instance

/-- The faithful native forget functor reflects monicity of the component map. -/
instance commonPieceAmbientMap_mono (i : atlas.cover.I₀) :
    Mono (commonPieceAmbientMap P valid atlas hA i) := by
  apply fullSubcategory_mono (quasiCoherentModulesProperty.prop (.mk (op (atlas.cover.X i))))
  change Mono (commonPieceAmbientMapNative P valid atlas hA i)
  infer_instance

/-- Flat pullback preserves the original component embedding, by the
constructed original-source pullback isomorphism and native inclusion square. -/
theorem commonPieceAmbientMap_flat_mono (i : atlas.cover.I₀) {Y : Scheme.{u}}
    (g : Y ⟶ atlas.cover.X i) (flat : Flat g) :
    Mono ((quasiCoherentModulesPseudofunctor.map g.op.toLoc).toFunctor.map
      (commonPieceAmbientMap P valid atlas hA i)) := by
  letI : Flat g := flat
  let E := residualAmbientFamily P valid atlas hA
  let Ti : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i)
  let ci : CommonSplittingChart B Ti := atlas.splitting i
  let di : CommonLawSplittingChart P Ti ci := atlas.lawSplitting i
  haveI : IsIso (E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i))) :=
    (residualAmbientFamily_properties P valid atlas hA).2.1 _
  haveI : Mono ((Scheme.Modules.pullback g).map (chartInclusion P valid atlas hA Ti ci di)) :=
    chartInclusion_pullback_mono P valid atlas hA (CoGrothendieck.cartesianLift Ti.fiber g) ci di
  apply fullSubcategory_mono (quasiCoherentModulesProperty.prop (.mk (op Y)))
  change Mono ((Scheme.Modules.pullback g).map
    ((chartInclusion P valid atlas hA Ti ci di ≫ (residualAmbientIso P valid atlas hA Ti).inv) ≫
      (asIso (E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i)))).inv))
  rewrite [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The actual original source overlap isomorphism is equivariant in the
actual reconstructed ambient, before any ordinary descent coherence is used. -/
theorem commonOverlapSourceIso_ambient (i j : atlas.cover.I₀) :
    let E := residualAmbientFamily P valid atlas hA
    let Ti : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i)
    let Tj : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f j)
    let Ty : CoGrothendieck F := overlapTest atlas.point atlas.cover i j
    let gi : Ty ⟶ Ti := overlapLeft atlas.point atlas.cover i j
    let gj : Ty ⟶ Tj := overlapRight atlas.point atlas.cover i j
    (commonOverlapSourceIso P valid atlas hA i j).hom ≫
      (Scheme.Modules.pullback gj.base).map
        (chartInclusionToAmbient P valid atlas hA Tj (atlas.splitting j) (atlas.lawSplitting j)) ≫
      E.transition gj =
    (Scheme.Modules.pullback gi.base).map
        (chartInclusionToAmbient P valid atlas hA Ti (atlas.splitting i) (atlas.lawSplitting i)) ≫
      E.transition gi := by
  let E := residualAmbientFamily P valid atlas hA
  let Ti : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i)
  let Tj : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f j)
  let Ty : CoGrothendieck F := overlapTest atlas.point atlas.cover i j
  let gi : Ty ⟶ Ti := overlapLeft atlas.point atlas.cover i j
  let gj : Ty ⟶ Tj := overlapRight atlas.point atlas.cover i j
  let ni := (Scheme.Modules.pullback gi.base).map
    (chartInclusion P valid atlas hA Ti (atlas.splitting i) (atlas.lawSplitting i))
  let nj := (Scheme.Modules.pullback gj.base).map
    (chartInclusion P valid atlas hA Tj (atlas.splitting j) (atlas.lawSplitting j))
  let ci := (chartAmbientPullbackIso P valid atlas hA gi).hom
  let cj := (chartAmbientPullbackIso P valid atlas hA gj).hom
  have square : (commonOverlapSourceIso P valid atlas hA i j).hom ≫ nj ≫ cj = ni ≫ ci :=
    commonOverlapSourceIso_inclusion P valid atlas hA i j
  change (commonOverlapSourceIso P valid atlas hA i j).hom ≫
      (Scheme.Modules.pullback gj.base).map
        (chartInclusion P valid atlas hA Tj (atlas.splitting j) (atlas.lawSplitting j) ≫
          (residualAmbientIso P valid atlas hA Tj).inv) ≫ E.transition gj =
    (Scheme.Modules.pullback gi.base).map
        (chartInclusion P valid atlas hA Ti (atlas.splitting i) (atlas.lawSplitting i) ≫
          (residualAmbientIso P valid atlas hA Ti).inv) ≫ E.transition gi
  rewrite [Functor.map_comp, Functor.map_comp]
  exact change_inclusion_frames (commonOverlapSourceIso P valid atlas hA i j).hom ni nj ci cj
    (residualAmbientIso P valid atlas hA Ty).inv
    ((Scheme.Modules.pullback gi.base).map (residualAmbientIso P valid atlas hA Ti).inv)
    ((Scheme.Modules.pullback gj.base).map (residualAmbientIso P valid atlas hA Tj).inv)
    (E.transition gi) (E.transition gj) square
    (residualAmbientIso_transition_inv P valid atlas hA gi)
    (residualAmbientIso_transition_inv P valid atlas hA gj)

end SHIGURE.StackQuantities.ResidualPieceSources
