import Formal.SHIGURE.Part4.HomologicalFoundations.TorSequence

/-!
# Exact functors on the class of a cycle (Theorem 12.9)

Implementation notes. Work with the kernel and cokernel of the chosen
homology data, allowing the functor to preserve them up to isomorphism.
This gives a formula on generalized elements suitable for the snake lemma.
-/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory Limits HomologicalComplex

universe u v
variable {C : Type u} {D : Type v} [Category C] [Category D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Applying an exact functor to a represented class amounts to applying
it to the representative and then taking the class. -/
theorem map_class (T : ShortComplex C) {A : C} (x : A ⟶ T.X₂) (hx : x ≫ T.g = 0)
    (hy : F.map x ≫ (T.map F).g = 0) :
    (T.map F).liftCycles (F.map x) hy ≫ (T.map F).homologyπ ≫ (T.mapHomologyIso F).hom =
      F.map (T.liftCycles x hx ≫ T.homologyπ) := by
  let h := T.homologyData.left
  rw [h.mapHomologyIso_eq F, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    ← Category.assoc _ _ (F.map h.homologyIso.inv),
    (h.map F).homologyπ_comp_homologyIso_hom]
  have he : (T.map F).liftCycles (F.map x) hy ≫ (h.map F).cyclesIso.hom =
      F.map (T.liftCycles x hx ≫ h.cyclesIso.hom) := by
    rw [← cancel_mono (F.map h.i), ← Functor.map_comp]
    change _ ≫ (h.map F).i = _
    rw [Category.assoc, (h.map F).cyclesIso_hom_comp_i, ShortComplex.liftCycles_i,
      Category.assoc, h.cyclesIso_hom_comp_i, ShortComplex.liftCycles_i]
  rw [← Category.assoc, ← Category.assoc, he, Category.assoc]
  change F.map _ ≫ F.map h.π ≫ F.map h.homologyIso.inv = _
  rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, ← Category.assoc _ h.π,
    ← h.homologyπ_comp_homologyIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end SHIGURE.DerivedTensor.FlatChange
