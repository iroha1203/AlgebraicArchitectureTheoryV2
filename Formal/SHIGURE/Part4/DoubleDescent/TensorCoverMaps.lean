import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverCarriers
import Formal.SHIGURE.Part2.Families.StructuredDescent

/-!
# Descent of all maps of tensor primitives in Theorem 10.3

## Implementation notes

Project each compatible family of maps onto the canonical module descent
data at each sort. Lemma B.4 recovers the sheaf maps, and the pullback
comparison for a finite tensor reflects both preservation equations.
Using the realization comparison of Lemma 6.2 directly would require
prescribed ranks and a Law presentation absent from these primitives.
-/

noncomputable section
namespace SHIGURE.TensorCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor Opposite SchemeDescent RealizationFamilies
universe u v
variable {sig : Signature.{u}} {X Y Z : Scheme.{u}}

variable (cover : FppfCover.{u,v} X) {A B : QuasiCoherentSchemeTensorStructure X sig}

/-- The structured pseudofunctor forgets to the existing quasi-coherent
module pseudofunctor at each sort. Implementation notes: fiber maps and
their naturality are the actual carrier functor and sheaf pullback; this
connection lets structured descent reuse the existing module descent. -/
def carrierStrong (s : sig.SortType) :
    StrongTrans (models sig)
      quasiCoherentModulesPseudofunctor where
  app X := (carrierFunctor (sig := sig) X.as.unop s).toCatHom
  naturality f := Cat.Hom.isoMk (NatIso.ofComponents (fun _ =>
    ObjectProperty.isoMk _ (Iso.refl _)) (by
      intro M N h
      apply ObjectProperty.hom_ext
      change (Scheme.Modules.pullback f.as.unop).map (h.hom.onSort s) ≫ 𝟙 _ =
        𝟙 _ ≫ (Scheme.Modules.pullback f.as.unop).map (h.hom.onSort s)
      simp only [Category.id_comp, Category.comp_id]))
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    have eq : η = 𝟙 _ := Subsingleton.elim _ _
    subst η
    simp
  naturality_id X := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply ObjectProperty.hom_ext
    change (𝟙 _ ≫ (Scheme.Modules.pullbackId X.as.unop).hom.app (A.obj.carrier s)) =
      (Scheme.Modules.pullbackId X.as.unop).hom.app (A.obj.carrier s) ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply ObjectProperty.hom_ext
    change (𝟙 _ ≫ (Scheme.Modules.pullbackComp g.as.unop f.as.unop).inv.app
      (A.obj.carrier s)) =
      (Scheme.Modules.pullbackComp g.as.unop f.as.unop).inv.app (A.obj.carrier s) ≫
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (Scheme.Modules.pullback g.as.unop).map (𝟙 _) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rw [(Scheme.Modules.pullback g.as.unop).map_id]
    rfl

/-- Apply the carrier strong transformation to a map between canonical structured descent data. -/
private def carrierDescentMap
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) {A B : QuasiCoherentSchemeTensorStructure X sig}
    (m : (comparison sig cover).obj A ⟶
      (comparison sig cover).obj B) (s : sig.SortType) :
    (fppfModuleComparison cover).obj ((carrierFunctor (sig := sig) X s).obj A) ⟶
      (fppfModuleComparison cover).obj ((carrierFunctor (sig := sig) X s).obj B) :=
  ((strongTransToDescentDataIso (carrierStrong s) cover.f).app A).inv ≫
    (strongTransDescentFunctor (carrierStrong s) cover.f).map m ≫
      ((strongTransToDescentDataIso (carrierStrong s) cover.f).app B).hom

/-- The carrier descent map retains every original local sheaf map. -/
private theorem carrierDescentMap_hom {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) {A B : QuasiCoherentSchemeTensorStructure X sig}
    (m : (comparison sig cover).obj A ⟶
      (comparison sig cover).obj B) (s : sig.SortType) (i : cover.I₀) :
    ((carrierDescentMap cover m s).hom i).hom =
      (m.hom i).hom.onSort s := by
  simp only [carrierDescentMap, DescentData.comp_hom,
    strongTransDescentFunctor_map_hom]
  change (𝟙 _ ≫ (m.hom i).hom.onSort s ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

/-- Use effective descent of quasi-coherent modules in Lemma B.4 to
recover the global sheaf map at a sort, without an invertibility condition. -/
private def descendedCarrierMap
    (m : (comparison sig cover).obj A ⟶ (comparison sig cover).obj B) (s : sig.SortType) :
    A.obj.carrier s ⟶ B.obj.carrier s := by
  letI := fppfModuleComparison_isEquivalence cover
  exact ((fppfModuleComparison cover).preimage (carrierDescentMap cover m s)).hom

/-- The module comparison recovers each local component, which lets us
check preservation of primitives on the original fppf family. -/
private theorem descendedCarrierMap_eq
    (m : (comparison sig cover).obj A ⟶ (comparison sig cover).obj B)
    (s : sig.SortType) (i : cover.I₀) :
    (Scheme.Modules.pullback (cover.f i)).map (descendedCarrierMap cover m s) =
      (m.hom i).hom.onSort s := by
  letI := fppfModuleComparison_isEquivalence cover
  exact (congrArg (fun h => (h.hom i).hom)
    ((fppfModuleComparison cover).map_preimage (carrierDescentMap cover m s))).trans
    (carrierDescentMap_hom cover m s i)

/-- Reflect the preservation squares for each total operation and quantity
of Setting 10.1, including the empty input tensor for specified elements. -/
private def descendedStructureMap
    (m : (comparison sig cover).obj A ⟶ (comparison sig cover).obj B) : A.obj ⟶ B.obj where
  onSort := descendedCarrierMap cover m
  preservesTotal op := by
    apply operation_preservation_of_fppf cover A.property B.property
    intro i
    simp only [descendedCarrierMap_eq]
    exact (m.hom i).hom.preservesTotal op
  preservesQuantity q := by
    apply operation_preservation_of_fppf cover A.property B.property
    intro i
    simp only [descendedCarrierMap_eq]
    exact (m.hom i).hom.preservesQuantity q

/-- The Hom assertion of Theorem 10.3 for arbitrary quasi-coherent
tensor primitives. The inverse on maps recovers the given local family,
and fppf detection of equality makes this recovery unique. -/
def fullyFaithful (sig : Signature.{u}) (cover : FppfCover.{u,v} X) :
    (comparison sig cover).FullyFaithful where
  preimage m := ObjectProperty.homMk (descendedStructureMap cover m)
  map_preimage m := by
    apply DescentData.hom_ext
    intro i
    apply ObjectProperty.hom_ext
    apply SchemeTensorStructure.Hom.ext
    intro s
    exact descendedCarrierMap_eq cover m s i
  preimage_map {A B} m := by
    apply ObjectProperty.hom_ext
    apply SchemeTensorStructure.Hom.ext
    intro s
    apply quasiCoherentMap_eq_of_fppf cover (A.property s) (B.property s)
    intro i
    exact descendedCarrierMap_eq cover ((comparison sig cover).map m) s i

end SHIGURE.TensorCover
