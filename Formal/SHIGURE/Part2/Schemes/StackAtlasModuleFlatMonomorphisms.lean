import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleAmbientMaps
import Formal.SHIGURE.Part2.Schemes.StackAtlasFlatLocalLifts
import Formal.SHIGURE.Part2.Schemes.AffineLocalModuleMonomorphisms

/-! # Monicity of the original atlas source on flat tests

Only flat pullbacks of the original atlas morphism are assumed monic. Good
flat-legged lifts and the actual comparison maps carry this property to the
constructed source family. No monicity on arbitrary nonflat tests is used.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
open SHIGURE.StackQuantities
universe u
/-- The actual quasi-coherent module pseudofunctor on schemes. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- An actual descent isomorphism is an isomorphism on every original component. -/
private def flatMonoComponentIso {C : Type*} [Category C]
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {S : C}
    {ι : Type*} {U : ι → C} {f : ∀ i, U i ⟶ S}
    {D E : P.DescentData f} (e : D ≅ E) (i : ι) : D.obj i ≅ E.obj i where
  hom := e.hom.hom i
  inv := e.inv.hom i
  hom_inv_id := congrArg (fun d => d.hom i) e.hom_inv_id
  inv_hom_id := congrArg (fun d => d.hom i) e.inv_hom_id

/-- Faithfulness of the actual fppf comparison reflects componentwise monicity. -/
private theorem flatMono_of_cover {S : Scheme.{u}} (cover : FppfCover.{u,u} S)
    {M N : Q.obj (.mk (op S))} (f : M ⟶ N)
    (localMono : ∀ i, Mono ((Q.map (cover.f i).op.toLoc).toFunctor.map f)) : Mono f := by
  constructor
  intro P a b h
  apply atlasFppfModule_hom_ext cover
  intro i
  letI := localMono i
  apply (cancel_mono ((Q.map (cover.f i).op.toLoc).toFunctor.map f)).1
  exact (CategoryTheory.Functor.map_comp _ a f).symm.trans
    ((congrArg ((Q.map (cover.f i).op.toLoc).toFunctor.map) h).trans
      (CategoryTheory.Functor.map_comp _ b f))

/-- A commutative comparison square transports the monicity of its actual right map. -/
private theorem flatMono_of_square {C : Type*} [Category C] {A B C' D : C}
    (f : A ⟶ B) (b : B ⟶ D) (e : A ≅ C') (g : C' ⟶ D) [Mono g]
    (h : f ≫ b = e.hom ≫ g) : Mono f := by
  haveI : Mono (f ≫ b) := h.symm ▸ inferInstance
  exact mono_of_mono f b

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {A : StackAtlasModuleAction F x}
    (E : ModuleOnStackData F) (hQC : E.IsQuasiCoherent)
    (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    (m : StackAtlasModuleAction.Hom A
      (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x))
    (componentMono : ∀ {Z : Scheme.{u}} (g : Z ⟶ X), Flat g →
      Mono ((Q.map g.op.toLoc).toFunctor.map m.hom))
    {T : CoGrothendieck F}

include componentMono in
/-- Flat-legged actual local lifts detect monicity of the descended original atlas map. -/
theorem ambientQCMap_mono_of_flat_legs (s : StackAtlasLocalLifts F x T)
    (flatLeg : ∀ i, Flat (s.leg i)) : Mono (s.ambientQCMap E hQC hCart hCoh hF m) := by
  apply flatMono_of_cover s.cover
  intro i
  letI : IsIso ((s.descendedModuleComparison A).hom.hom i) :=
    (flatMonoComponentIso (s.descendedModuleComparison A) i).isIso_hom
  letI : IsIso ((E.atlasDescentIso hQC hCart hCoh hF x s).hom.hom i) :=
    (flatMonoComponentIso (E.atlasDescentIso hQC hCart hCoh hF x s) i).isIso_hom
  letI := componentMono (s.leg i) (flatLeg i)
  rewrite [s.ambientQCMap_local E hQC hCart hCoh hF m i]
  infer_instance

/-- A good flat-legged cover remains good after any actual flat scheme pullback. -/
private theorem pullback_flat_legs (s : StackAtlasLocalLifts F x T)
    (flatLeg : ∀ i, Flat (s.leg i)) {Z : Scheme.{u}} (q : Z ⟶ T.base) [Flat q] :
    ∀ i, Flat ((s.pullback q).leg i) := by
  intro i
  letI := flatLeg i
  haveI : Flat (s.cover.pullbackHom q i) := by
    change Flat (pullback.snd q (s.cover.f i))
    infer_instance
  change Flat (s.cover.pullbackHom q i ≫ s.leg i)
  infer_instance

include componentMono in
/-- Original flat pullback monicity transports to every flat pullback of
any chosen source comparison, using a genuine good lifting cover. -/
theorem ambientQCMap_flat_pullback_mono_of_good_lifts
    (s good : StackAtlasLocalLifts F x T) (flatLeg : ∀ i, Flat (good.leg i))
    {Z : Scheme.{u}} (q : Z ⟶ T.base) (hq : Flat q) :
    Mono ((Q.map q.op.toLoc).toFunctor.map (s.ambientQCMap E hQC hCart hCoh hF m)) := by
  letI := hq
  letI := hF Z
  let t := good.pullback q
  let f := CoGrothendieck.cartesianLift T.fiber q
  haveI : Mono (t.ambientQCMap E hQC hCart hCoh hF m) :=
    t.ambientQCMap_mono_of_flat_legs E hQC hCart hCoh hF m componentMono
      (good.pullback_flat_legs flatLeg q)
  have h := s.ambientQCMap_comparisonAlong E hQC hCart hCoh hF t f m
  exact flatMono_of_square _ _ (s.comparisonAlong t A f) _ h

include componentMono in
/-- A flat original test supplies good lifts geometrically; the chosen
source itself therefore has monic pullback along every flat scheme map. -/
theorem ambientQCMap_flat_pullback_mono
    (s : StackAtlasLocalLifts F x T)
    (atlas : StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F x)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f ∧ Surjective f))
    (flat : StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F T.fiber)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f))
    {Z : Scheme.{u}} (q : Z ⟶ T.base) (hq : Flat q) :
    Mono ((Q.map q.op.toLoc).toFunctor.map (s.ambientQCMap E hQC hCart hCoh hF m)) := by
  obtain ⟨good,hgood⟩ := stackAtlasFlatLocalLifts_nonempty F x atlas T.fiber flat
  exact s.ambientQCMap_flat_pullback_mono_of_good_lifts E hQC hCart hCoh hF
    m componentMono good hgood q hq

include componentMono in
/-- Affine flat pullbacks of a flat test detect monicity of the actual native source map. -/
theorem ambientMap_mono_on_flatTest (s : StackAtlasLocalLifts F x T)
    (atlas : StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F x)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f ∧ Surjective f))
    (flat : StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F T.fiber)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f)) :
    Mono (s.ambientMap E hQC hCart hCoh hF m) := by
  change Mono ((s.ambientQCMap E hQC hCart hCoh hF m).hom)
  apply affineLocal_monoUnderlying
  intro U
  exact s.ambientQCMap_flat_pullback_mono E hQC hCart hCoh hF m componentMono
    atlas flat U.property.fromSpec inferInstance

include componentMono in
/-- The quasi-coherent category reflects the resulting native monomorphism. -/
theorem ambientQCMap_mono_on_flatTest (s : StackAtlasLocalLifts F x T)
    (atlas : StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F x)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f ∧ Surjective f))
    (flat : StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F T.fiber)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f)) :
    Mono (s.ambientQCMap E hQC hCart hCoh hF m) := by
  have h := s.ambientMap_mono_on_flatTest E hQC hCart hCoh hF m componentMono atlas flat
  change Mono ((ObjectProperty.ι _).map (s.ambientQCMap E hQC hCart hCoh hF m)) at h
  exact (ObjectProperty.ι _).mono_of_mono_map h

end StackAtlasLocalLifts

namespace StackAtlasModuleAction
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} (A : StackAtlasModuleAction F x)
    (atlas : StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F x)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f ∧ Surjective f))
    (E : ModuleOnStackData F) (hQC : E.IsQuasiCoherent)
    (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    (m : Hom A (ofModuleOnStackData E hQC hCart hCoh hF x))

/-- Flat pullback monicity of the single original atlas morphism implies
native monicity of the actual descended family map on every original flat test. -/
theorem ambientTestMap_mono
    (componentMono : ∀ {Z : Scheme.{u}} (g : Z ⟶ X), Flat g →
      Mono ((Q.map g.op.toLoc).toFunctor.map m.hom))
    {T : CoGrothendieck F}
    (flat : StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F T.fiber)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f)) :
    Mono (A.ambientTestMap atlas E hQC hCart hCoh hF m T) := by
  change Mono ((testLifts atlas T).ambientMap E hQC hCart hCoh hF m)
  exact (testLifts atlas T).ambientMap_mono_on_flatTest E hQC hCart hCoh hF
    m componentMono atlas flat

end StackAtlasModuleAction


end SHIGURE.SchemeDescent
