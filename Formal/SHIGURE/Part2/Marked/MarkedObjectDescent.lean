import Formal.SHIGURE.Part2.Families.StructuredDescent
import Formal.SHIGURE.Part2.Marked.MarkedPullbackCoherence
import Formal.SHIGURE.Part2.Schemes.AffineModuleEpimorphisms
import Formal.SHIGURE.Part2.Schemes.FppfEpimorphisms

/-! # Effective descent of actual marked objects

The underlying multilinear structure descends through its original
structured comparison. A marking is a morphism from the canonical descent
of the actual named free sheaf to each carrier descent datum. Module Hom
descent constructs the global marking; local epimorphisms are reflected
on the original fppf family.
-/

universe u v
namespace SHIGURE.RealizationFamilies.Marked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open Opposite SchemeDescent
noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)

/-- The original named finite free sheaf, viewed in the actual
quasi-coherent fiber used by module descent. -/
def markedDescentFree (X : Scheme.{u}) (m : ℕ) :
    quasiCoherentModulesPseudofunctor.obj (.mk (op X)) :=
  ⟨freeModuleSheaf X m, freeModuleSheaf_quasiCoherent X m⟩

/-- Genuine marking descent data: actual structured descent and actual
compatible carrier morphisms from the canonically restricted named free
sources. The local marking maps are epimorphisms of actual sheaves. -/
structure MarkedObjectDescentData {X : Scheme.{u}} (cover : FppfCover.{u,v} X) where
  realization : FppfRealizationDescentData P rank cover
  marking (s : sig.SortType) :
    (fppfModuleComparison cover).obj (markedDescentFree X (generators s)) ⟶
      (strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f).obj realization
  epi (s : sig.SortType) (i : cover.I₀) : Epi ((marking s).hom i).hom

/-- The actual structured object supplied by effective descent. -/
def markedDescentAllRealization {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) : allSchemeRealizations P rank X := by
  letI := fppfRealizationComparison_isEquivalence P rank cover
  exact (fppfRealizationComparison P rank cover).objPreimage D.realization

/-- The actual structured descent counit retains its original components. -/
def markedDescentAllComparison {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) :
    (fppfRealizationComparison P rank cover).obj
      (markedDescentAllRealization P generators rank cover D) ≅ D.realization := by
  letI := fppfRealizationComparison_isEquivalence P rank cover
  exact (fppfRealizationComparison P rank cover).objObjPreimageIso D.realization

/-- The descended realization's actual quasi-coherent carrier. -/
def markedDescentCarrier {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) (s : sig.SortType) :
    quasiCoherentModulesPseudofunctor.obj (.mk (op X)) :=
  (allSchemeCarrierFunctor P rank X s).obj (markedDescentAllRealization P generators rank cover D)

/-- Carrier descent agrees with the structured counit through the
canonical strong transformation to actual quasi-coherent modules. -/
def markedDescentCarrierComparison {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) (s : sig.SortType) :
    (fppfModuleComparison cover).obj (markedDescentCarrier P generators rank cover D s) ≅
      (strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f).obj D.realization :=
  ((strongTransToDescentDataIso (schemeCarrierStrongTrans P rank s) cover.f).app
    (markedDescentAllRealization P generators rank cover D)).symm ≪≫
      (strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f).mapIso
        (markedDescentAllComparison P generators rank cover D)

/-- Module Hom descent constructs the global marking from its original
compatible local morphisms; no global marking is supplied as input. -/
def markedDescendedMarking {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) (s : sig.SortType) :
    markedDescentFree X (generators s) ⟶ markedDescentCarrier P generators rank cover D s := by
  letI := fppfModuleComparison_isEquivalence cover
  exact (fppfModuleComparison cover).preimage
    (D.marking s ≫ (markedDescentCarrierComparison P generators rank cover D s).inv)

/-- The reconstructed marking restricts to the original carrier descent
map through the actual structured counit. -/
theorem markedDescendedMarking_map {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) (s : sig.SortType) :
    (fppfModuleComparison cover).map (markedDescendedMarking P generators rank cover D s) ≫
      (markedDescentCarrierComparison P generators rank cover D s).hom = D.marking s := by
  letI := fppfModuleComparison_isEquivalence cover
  change (fppfModuleComparison cover).map ((fppfModuleComparison cover).preimage _) ≫ _ = _
  rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Evaluate an actual descent-data isomorphism on one original covering component. -/
private def descentComponentIso {C : Type*} [Category* C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {X : C} {I : Type*} {U : I → C}
    {f : ∀ i, U i ⟶ X} {D E : F.DescentData f} (e : D ≅ E) (i : I) : D.obj i ≅ E.obj i where
  hom := e.hom.hom i
  inv := e.inv.hom i
  hom_inv_id := congrArg (fun m : D ⟶ D => m.hom i) e.hom_inv_id
  inv_hom_id := congrArg (fun m : E ⟶ E => m.hom i) e.inv_hom_id

/-- The carrier part of the effective counit on each original component. -/
def markedDescentCarrierLocalIso {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) (s : sig.SortType) (i : cover.I₀) :
    (Scheme.Modules.pullback (cover.f i)).obj (markedDescentCarrier P generators rank cover D s).obj ≅
      (D.realization.obj i).obj.2.carrier s :=
  (ObjectProperty.ι (fun M : (cover.X i).Modules => IsQuasiCoherentModule M)).mapIso
    (descentComponentIso (markedDescentCarrierComparison P generators rank cover D s) i)

/-- The global marking has precisely the original local map, followed
by the actual carrier comparison and no independently chosen map. -/
theorem markedDescendedMarking_local {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) (s : sig.SortType) (i : cover.I₀) :
    (Scheme.Modules.pullback (cover.f i)).map
        (markedDescendedMarking P generators rank cover D s).hom ≫
      (markedDescentCarrierLocalIso P generators rank cover D s i).hom = ((D.marking s).hom i).hom := by
  exact congrArg (fun m => (m.hom i).hom)
    (markedDescendedMarking_map P generators rank cover D s)

/-- The local epimorphic markings make the reconstructed actual sheaf
marking epimorphic on the original fppf family. -/
theorem markedDescendedMarking_epi {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) (s : sig.SortType) :
    Epi (markedDescendedMarking P generators rank cover D s).hom := by
  apply epi_of_fppfModulePullbacks _ (freeModuleSheaf_quasiCoherent X (generators s))
    (markedDescentCarrier P generators rank cover D s).property cover
  intro i
  have composite : Epi ((Scheme.Modules.pullback (cover.f i)).map
      (markedDescendedMarking P generators rank cover D s).hom ≫
        (markedDescentCarrierLocalIso P generators rank cover D s i).hom) := by
    rw [markedDescendedMarking_local]
    exact D.epi s i
  exact (epi_comp_iff_of_isIso _ _).mp composite

/-- The actual coefficient structure map supplied by structured descent. -/
def markedObjectDescentBase {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) : X ⟶ Spec (CommRingCat.of k) :=
  (markedDescentAllRealization P generators rank cover D).obj.1.as

/-- Effective marked descent constructs the original marked realization,
with its actual sheaf carriers, operations, Laws and epimorphic markings. -/
def markedObjectDescent {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) :
    SchemeMarkedRealization P generators rank (markedObjectDescentBase P generators rank cover D) :=
  ⟨{ realization := ⟨(markedDescentAllRealization P generators rank cover D).obj.2,
        (markedDescentAllRealization P generators rank cover D).property⟩
     marking := fun s => (markedDescendedMarking P generators rank cover D s).hom },
    fun s => markedDescendedMarking_epi P generators rank cover D s⟩

/-- Each original component has its actual named local free source,
obtained from the canonical pulled-back free sheaf by its fixed comparison. -/
def markedDescentLocalObject {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) (i : cover.I₀) :
    SchemeMarkedRealization P generators rank (D.realization.obj i).obj.1.as := by
  refine ⟨{ realization := ⟨(D.realization.obj i).obj.2, (D.realization.obj i).property⟩
            marking := fun s => (freeModuleSheafPullbackIso (cover.f i) (generators s)).inv ≫
              ((D.marking s).hom i).hom }, ?_⟩
  intro s
  letI := D.epi s i
  infer_instance

/-- The structured counit identifies the actual descended base map on
precisely each original component. -/
theorem markedObjectDescent_base {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) (i : cover.I₀) :
    cover.f i ≫ markedObjectDescentBase P generators rank cover D = (D.realization.obj i).obj.1.as :=
  Discrete.eq_of_hom (((markedDescentAllComparison P generators rank cover D).hom.hom i).hom.1)

/-- The carrier comparison is exactly the original structure counit on
the named component; its strong-transformation comparison is the identity. -/
theorem markedDescentCarrierLocalIso_hom {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) (s : sig.SortType) (i : cover.I₀) :
    (markedDescentCarrierLocalIso P generators rank cover D s i).hom =
      ((markedDescentAllComparison P generators rank cover D).hom.hom i).hom.2.onSort s := by
  change (((strongTransToDescentDataIso (schemeCarrierStrongTrans P rank s) cover.f).inv.app
      (markedDescentAllRealization P generators rank cover D)).hom i).hom ≫
    (((strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f).map
      (markedDescentAllComparison P generators rank cover D).hom).hom i).hom = _
  rw [strongTransToDescentDataIso_inv_app_hom, strongTransDescentFunctor_map_hom]
  change (𝟙 _ ≫ _) = _
  rw [Category.id_comp]
  rfl

/-- The effective marked object restricts to each original marked
component through the original structure counit and the unchanged named
free-source comparison. -/
def markedObjectDescent_iso {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : MarkedObjectDescentData P generators rank cover) (i : cover.I₀) :
    (schemeMarkedBaseCongrFunctor P generators rank (markedObjectDescent_base P generators rank cover D i)).obj
      ((schemeMarkedPullback P generators rank (cover.f i)
        (markedObjectDescentBase P generators rank cover D)).obj
          (markedObjectDescent P generators rank cover D)) ≅
      markedDescentLocalObject P generators rank cover D i := by
  let A := (schemeMarkedBaseCongrFunctor P generators rank
    (markedObjectDescent_base P generators rank cover D i)).obj
      ((schemeMarkedPullback P generators rank (cover.f i)
        (markedObjectDescentBase P generators rank cover D)).obj
          (markedObjectDescent P generators rank cover D))
  let B := markedDescentLocalObject P generators rank cover D i
  let e := descentComponentIso (markedDescentAllComparison P generators rank cover D) i
  let eStructure : A.obj.realization.obj ≅ B.obj.realization.obj :=
    { hom := e.hom.hom.2
      inv := e.inv.hom.2
      hom_inv_id := congrArg (fun m => m.hom.2) e.hom_inv_id
      inv_hom_id := congrArg (fun m => m.hom.2) e.inv_hom_id }
  let eRealization : A.obj.realization ≅ B.obj.realization := ObjectProperty.isoMk _ eStructure
  have preserves (s : sig.SortType) :
      A.obj.marking s ≫ eRealization.hom.hom.onSort s = B.obj.marking s := by
    change ((freeModuleSheafPullbackIso (cover.f i) (generators s)).inv ≫
      (Scheme.Modules.pullback (cover.f i)).map
        (markedDescendedMarking P generators rank cover D s).hom) ≫
      ((markedDescentAllComparison P generators rank cover D).hom.hom i).hom.2.onSort s = _
    rw [← markedDescentCarrierLocalIso_hom, Category.assoc, markedDescendedMarking_local]
    rfl
  let forward : A ⟶ B := ObjectProperty.homMk ⟨eRealization.hom, preserves⟩
  let backward : B ⟶ A := ObjectProperty.homMk
    ⟨eRealization.inv, fun s => by
      have h := congrArg (fun q => q ≫ eRealization.inv.hom.onSort s) (preserves s)
      have identity : eRealization.hom.hom.onSort s ≫ eRealization.inv.hom.onSort s = 𝟙 _ :=
        congrArg (fun m => m.hom.onSort s) eRealization.hom_inv_id
      dsimp only at h
      rw [Category.assoc, identity, Category.comp_id] at h
      exact h.symm⟩
  exact
    { hom := forward
      inv := backward
      hom_inv_id := (schemeMarked_hom_subsingleton P generators rank A A).elim _ _
      inv_hom_id := (schemeMarked_hom_subsingleton P generators rank B B).elim _ _ }

/-- Marked open-cover descent is the original fppf descent datum of the
same open immersions, with no replacement of its maps or objects. -/
abbrev MarkedOpenObjectDescentData {X : Scheme.{u}} (cover : Scheme.OpenCover.{v} X) :=
  MarkedObjectDescentData P generators rank (effectiveOpenCoverAsFppf cover)

/-- The actual base map obtained from marked open-cover descent. -/
def markedOpenObjectDescentBase {X : Scheme.{u}} (cover : Scheme.OpenCover.{v} X)
    (D : MarkedOpenObjectDescentData P generators rank cover) : X ⟶ Spec (CommRingCat.of k) :=
  markedObjectDescentBase P generators rank (effectiveOpenCoverAsFppf cover) D

/-- The actual marked object obtained by gluing a genuine open-cover datum. -/
def markedOpenObjectDescent {X : Scheme.{u}} (cover : Scheme.OpenCover.{v} X)
    (D : MarkedOpenObjectDescentData P generators rank cover) :
    SchemeMarkedRealization P generators rank (markedOpenObjectDescentBase P generators rank cover D) :=
  markedObjectDescent P generators rank (effectiveOpenCoverAsFppf cover) D

end
end SHIGURE.RealizationFamilies.Marked
