import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGroupoidLocalEquivariance
import Formal.SHIGURE.Part2.Schemes.FppfLocalModuleIsomorphisms

/-! # Descent of the actual residual transport on the original atlas relation -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualGroupoidSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Opposite SchemeDescent
open StackGeometry ResidualPieceSources ResidualGroupoidGeometry
universe u
/-- The quasi-coherent descent category compares both full relation sources inside their
common ambient module. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Naturally isomorphic comparison functors transfer monicity of the mapped original
inclusion. -/
private theorem mono_map_of_iso {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (e : F ≅ G) {M N : C} (m : M ⟶ N) [Mono (F.map m)] : Mono (G.map m) := by
  constructor
  intro Z p q h
  apply (cancel_mono (e.inv.app M)).1
  apply (cancel_mono (F.map m)).1
  simpa only [Category.assoc, e.inv.naturality m] using congrArg (· ≫ e.inv.app N) h

/-- The inverse ambient frame places both source inclusions in one codomain while preserving
their comparison square. -/
private theorem normalized_inclusion {C D : Type*} [Category* C] [Category* D]
    (H : C ⥤ D) {M N V W : C} (m : M ⟶ V) (n : N ⟶ W) (a : V ≅ W)
    (e : H.obj M ≅ H.obj N)
    (h : e.hom ≫ H.map n = H.map m ≫ H.map a.hom) :
    e.hom ≫ H.map (n ≫ a.inv) = H.map m := by
  rw [H.map_comp, ← Category.assoc, h, Category.assoc, ← H.map_comp,
    Iso.hom_inv_id, H.map_id, Category.comp_id]

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The actual ambient family determines its original atlas action. -/
def relationAmbientAction : StackAtlasModuleAction F atlas.point :=
  StackAtlasModuleAction.ofModuleOnStackData (residualAmbientFamily P valid atlas hA)
    (residualAmbientFamily_properties P valid atlas hA).1
    (residualAmbientFamily_properties P valid atlas hA).2.1
    (residualAmbientFamily_properties P valid atlas hA).2.2 hA.2.1 atlas.point

/-- The original universal structural isomorphism acts on the actual ambient. -/
def relationAmbientIso :
    (Q.map (AtlasGroupoid.source (representation P atlas hA)).op.toLoc).toFunctor.obj (ambientOnAtlas P valid atlas hA) ≅
      (Q.map (AtlasGroupoid.target (representation P atlas hA)).op.toLoc).toFunctor.obj (ambientOnAtlas P valid atlas hA) :=
  (relationAmbientAction P valid atlas hA).iso (AtlasGroupoid.source (representation P atlas hA))
    (AtlasGroupoid.target (representation P atlas hA)) (AtlasGroupoid.universalIso (representation P atlas hA))

/-- The original atlas residual module pulled along the relation source. -/
def relationSourceModule : Q.obj (.mk (op (representation P atlas hA).total)) :=
  (Q.map (AtlasGroupoid.source (representation P atlas hA)).op.toLoc).toFunctor.obj (commonAtlasResidualModule P valid atlas hA)

/-- The original atlas residual module pulled along the relation target. -/
def relationTargetModule : Q.obj (.mk (op (representation P atlas hA).total)) :=
  (Q.map (AtlasGroupoid.target (representation P atlas hA)).op.toLoc).toFunctor.obj (commonAtlasResidualModule P valid atlas hA)

/-- The common ambient is pulled along the actual relation source. -/
def relationAmbientModule : Q.obj (.mk (op (representation P atlas hA).total)) :=
  (Q.map (AtlasGroupoid.source (representation P atlas hA)).op.toLoc).toFunctor.obj (ambientOnAtlas P valid atlas hA)

/-- The original inclusion pulled to the relation source. -/
def relationSourceMap : relationSourceModule P valid atlas hA ⟶ relationAmbientModule P valid atlas hA :=
  (Q.map (AtlasGroupoid.source (representation P atlas hA)).op.toLoc).toFunctor.map (commonAtlasResidualMap P valid atlas hA)

/-- The target-pulled inclusion is transported into the same actual ambient. -/
def relationTargetMap : relationTargetModule P valid atlas hA ⟶ relationAmbientModule P valid atlas hA :=
  (Q.map (AtlasGroupoid.target (representation P atlas hA)).op.toLoc).toFunctor.map
    (commonAtlasResidualMap P valid atlas hA) ≫ (relationAmbientIso P valid atlas hA).inv

/-- Every flat scheme pullback preserves the target embedding, using the
original atlas inclusion's proved flat-pullback property. -/
theorem relationTargetMap_flat_mono {W : Scheme.{u}} (f : W ⟶ (representation P atlas hA).total) (flat : Flat f) :
    Mono ((Q.map f.op.toLoc).toFunctor.map (relationTargetMap P valid atlas hA)) := by
  let t := AtlasGroupoid.target (representation P atlas hA)
  let m := commonAtlasResidualMap P valid atlas hA
  letI : Flat f := flat
  haveI : Flat t := ResidualGroupoidGeometry.target_flat P atlas hA
  haveI : Mono ((Q.map (f ≫ t).op.toLoc).toFunctor.map m) :=
    commonAtlasResidualMap_flat_mono P valid atlas hA (f ≫ t) (by infer_instance)
  haveI : Mono ((Q.map f.op.toLoc).toFunctor.map ((Q.map t.op.toLoc).toFunctor.map m)) :=
    mono_map_of_iso (Cat.Hom.toNatIso (Q.mapComp' t.op.toLoc f.op.toLoc (f ≫ t).op.toLoc rfl)) m
  change Mono ((Q.map f.op.toLoc).toFunctor.map
    ((Q.map t.op.toLoc).toFunctor.map m ≫ (relationAmbientIso P valid atlas hA).inv))
  rewrite [Functor.map_comp]
  infer_instance

/-- The constructed original local source isomorphisms preserve the two
inclusions into the common actual relation ambient. -/
theorem localSourceIso_inclusion (i : atlas.cover.I₀ × atlas.cover.I₀) :
    (localSourceIso P valid atlas hA i).hom ≫
        (Q.map ((relationCover P atlas hA).f i).op.toLoc).toFunctor.map (relationTargetMap P valid atlas hA) =
      (Q.map ((relationCover P atlas hA).f i).op.toLoc).toFunctor.map (relationSourceMap P valid atlas hA) := by
  exact normalized_inclusion (Q.map ((relationCover P atlas hA).f i).op.toLoc).toFunctor
    (relationSourceMap P valid atlas hA)
    ((Q.map (AtlasGroupoid.target (representation P atlas hA)).op.toLoc).toFunctor.map (commonAtlasResidualMap P valid atlas hA))
    (relationAmbientIso P valid atlas hA) (localSourceIso P valid atlas hA i)
    (localSourceIso_equivariant P valid atlas hA i)

/-- The original flat double-overlap composites keep the target embedding monic. -/
theorem relationTargetMap_pair_mono (i j : (relationCover P atlas hA).I₀) :
    Mono ((Q.map (pullback.snd ((relationCover P atlas hA).f i) ((relationCover P atlas hA).f j) ≫
      (relationCover P atlas hA).f j).op.toLoc).toFunctor.map (relationTargetMap P valid atlas hA)) := by
  let C := relationCover P atlas hA
  letI : Flat (C.f i) := (C.map_prop i).1
  letI : Flat (C.f j) := (C.map_prop j).1
  exact relationTargetMap_flat_mono P valid atlas hA _ (by infer_instance)

/-- The actual local source comparisons glue by fppf full faithfulness to
the original full-source transport over the represented atlas relation. -/
def relationSourceIso : relationSourceModule P valid atlas hA ≅ relationTargetModule P valid atlas hA :=
  fppfLocalModuleIso (relationCover P atlas hA)
    (relationSourceModule P valid atlas hA) (relationTargetModule P valid atlas hA) (relationAmbientModule P valid atlas hA)
    (relationSourceMap P valid atlas hA) (relationTargetMap P valid atlas hA)
    (localSourceIso P valid atlas hA) (localSourceIso_inclusion P valid atlas hA) (relationTargetMap_pair_mono P valid atlas hA)

/-- The actual global source transport preserves its original normalized inclusion. -/
theorem relationSourceIso_inclusion :
    (relationSourceIso P valid atlas hA).hom ≫ relationTargetMap P valid atlas hA = relationSourceMap P valid atlas hA :=
  fppfLocalModuleIso_hom_inclusion (relationCover P atlas hA)
    (relationSourceModule P valid atlas hA) (relationTargetModule P valid atlas hA) (relationAmbientModule P valid atlas hA)
    (relationSourceMap P valid atlas hA) (relationTargetMap P valid atlas hA)
    (localSourceIso P valid atlas hA) (localSourceIso_inclusion P valid atlas hA) (relationTargetMap_pair_mono P valid atlas hA)

end SHIGURE.StackQuantities.ResidualGroupoidSources
