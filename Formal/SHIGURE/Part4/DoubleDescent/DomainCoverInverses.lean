import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverMaps

/-! # Local inverses of tensor maps preserving specified domains -/

noncomputable section
namespace SHIGURE.DomainCover
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorDomains
universe u v
variable {X : Scheme.{u}} {sig : Signature.{u}} (U : FppfCover.{u,v} X)
    {D E : Data sig U} (m : D ⟶ E)

/-- The local isomorphism test keeps all the original domain maps. -/
theorem isIso_iff : IsIso m ↔ ∀ i, IsIso ((evaluate U i).map m) := by
  refine ⟨fun _ _ => inferInstance, fun h => ?_⟩
  haveI : IsIso ((localValid sig U).ι.map m) := by
    change IsIso m.hom
    apply (CoeffPairs.isIso_iff m.hom).mpr
    intro i
    letI := h i
    exact (valid sig (U.X i)).ι.map_isIso ((evaluate U i).map m)
  exact (localValid sig U).fullyFaithfulι.isIso_of_isIso_map m

/-- The unique recovered map is invertible precisely when its original
pieces are invertible. -/
theorem globalMap_isIso_iff :
    IsIso (globalMap U m) ↔ ∀ i, IsIso ((evaluate U i).map m) := by
  refine Iff.trans ?_ (isIso_iff U m)
  constructor
  · intro h
    exact IsIso.of_isIso_fac_left (globalMap_square U m).symm
  · intro h
    letI := isEquivalence sig U
    haveI : IsIso ((comparison sig U).map (globalMap U m)) :=
      IsIso.of_isIso_fac_right (globalMap_square U m)
    exact isIso_of_reflects_iso _ (comparison sig U)

/-- Each inverse is recovered on the same chart, with the same
identifications of domains and partially defined operations. -/
theorem inverse_app (h : ∀ i, IsIso ((evaluate U i).map m)) (i : U.I₀) :
    letI := (globalMap_isIso_iff U m).mpr h
    letI := h i
    letI : Flat (U.f i) := (U.map_prop i).1
    (pull sig (U.f i)).map (inv (globalMap U m)) ≫ (chart U D i).hom =
      (chart U E i).hom ≫ inv ((evaluate U i).map m) := by
  letI := (globalMap_isIso_iff U m).mpr h
  letI := h i
  letI : Flat (U.f i) := (U.map_prop i).1
  apply (cancel_mono ((evaluate U i).map m)).mp
  rw [Category.assoc, ← globalMap_app, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

end SHIGURE.DomainCover
