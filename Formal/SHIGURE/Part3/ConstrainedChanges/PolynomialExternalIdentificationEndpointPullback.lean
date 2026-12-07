import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-! # The native model comparison on actual fixed-endpoint pullbacks

The common source record and its fixed identification are inputs to the
two actual transports. The chosen target is reached by the same original
fixed comparison on both sides.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {C M N : Type*} [Groupoid C] [Category M] [Category N]
  (F : C ⥤ Core M) {L R : M ⥤ N} (κ : L ≅ R)
  (a : Core M) (z : Core N) (δ : R.core.obj a ≅ z)

/-- Transport via the first native functor, using the comparison at the
source of the identification and at its fixed target. -/
def modelFixedEndpointOrderLeft : EndpointFiber F a ⥤ EndpointFiber (F ⋙ R.core) z :=
  endpointFiberMap (𝟭 C) L.core
    (Functor.leftUnitor _ ≪≫ Functor.isoWhiskerLeft F κ.core.symm) a z
    (κ.core.app a ≪≫ δ)

/-- Transport via the second native functor with the specified fixed target. -/
def modelFixedEndpointOrderRight : EndpointFiber F a ⥤ EndpointFiber (F ⋙ R.core) z :=
  endpointFiberMap (𝟭 C) R.core (Functor.leftUnitor _) a z δ

/-- The first native transport and the second native transport give the
same fixed identification on each original record. -/
theorem modelFixedEndpointOrder_identification (x : EndpointFiber F a)
    (square : L.mapIso x.iso.hom.iso ≪≫ κ.app a.of =
      κ.app (F.obj x.fst).of ≪≫ R.mapIso x.iso.hom.iso) :
    ((modelFixedEndpointOrderLeft F κ a z δ).obj x).iso.hom =
      ((modelFixedEndpointOrderRight F a z δ).obj x).iso.hom := by
  apply Core.hom_ext
  have normalized := congrArg
    (fun g => (κ.app (F.obj x.fst).of).inv ≫ g ≫ δ.hom.iso.hom)
    (congrArg Iso.hom square)
  simp only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc] at normalized
  change (𝟙 _ ≫ (κ.app (F.obj x.fst).of).inv) ≫
      L.map x.iso.hom.iso.hom ≫ ((κ.app a.of).hom ≫ δ.hom.iso.hom) =
    𝟙 _ ≫ R.map x.iso.hom.iso.hom ≫ δ.hom.iso.hom
  simp only [Category.id_comp]
  exact normalized

/-- The actual comparison on the fixed-endpoint pullback uses the same
original record, with its identifying triangle supplied by native κ. -/
def modelFixedEndpointOrderComparison
    (square : ∀ x : EndpointFiber F a, L.mapIso x.iso.hom.iso ≪≫ κ.app a.of =
      κ.app (F.obj x.fst).of ≪≫ R.mapIso x.iso.hom.iso) :
    modelFixedEndpointOrderLeft F κ a z δ ≅ modelFixedEndpointOrderRight F a z δ :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    simp only [Iso.refl_hom]
    rw [(F ⋙ R.core).map_id, ((Functor.const (Discrete PUnit.{1})).obj z).map_id,
      Category.id_comp, Category.comp_id]
    exact (modelFixedEndpointOrder_identification F κ a z δ x (square x)).symm)) (by
    intro x y f
    apply CategoricalPullback.hom_ext
    · change f.fst ≫ 𝟙 _ = 𝟙 _ ≫ f.fst
      rw [Category.comp_id, Category.id_comp]
    · apply Subsingleton.elim)

end SHIGURE.ConstrainedChanges
