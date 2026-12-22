import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorCoherence

/-! # Pullback coherence for models of specified ranks and Laws (Theorem 22.2a(1))

## Implementation notes

We compare the components of the natural transformations in the category
of models. Rebasing changes the proof of the object conditions, whereas
transport along equal scheme maps also identifies the pulled-back tables.
Keeping both steps explicit lets us use the faithful inclusion to check
the diagrams without choosing frames or restricting the scheme maps.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.TensorTables

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

variable {X Y Z W : Scheme.{u}} {k : Type u} [CommRing k] {σ : Signature.{u}}
  (P : AffineLawPresentation k σ) (n : σ.SortType → ℕ)
  (b : X ⟶ Spec (CommRingCat.of k))

/-- Transport of the model pullback for Theorem 22.2a(1). Postcomposition
with the given structure map identifies the bases of the two functors. -/
noncomputable def modelTransport {f g : Y ⟶ X} (h : f = g) :
    modelPullback P n b f ⋙ modelRebase P n (congrArg (· ≫ b) h) ≅ modelPullback P n b g := by
  subst g
  exact Iso.refl _

/-- The inclusion of models takes the transport component to the canonical
identification of the two pullbacks of the underlying tensor table. -/
theorem model_transport_hom {f g : Y ⟶ X} (h : f = g) (A : Models P n b) :
    ((modelTransport P n b h).hom.app A).hom = (transport h A.obj).hom := by
  subst g
  rfl

/-- Reindexing the Law tests along equal base maps keeps every comparison
of tables, as used in the pullback diagrams of Theorem 22.2a(1). -/
theorem model_rebase_map_hom {a c : X ⟶ Spec (CommRingCat.of k)} (h : a = c)
    {A B : Models P n a} (m : A ⟶ B) :
    ((modelRebase P n h).map m).hom = m.hom := rfl

/-- The inclusion identifies pullback of an arbitrary model comparison
with the tensor table functor on that comparison. -/
theorem model_pullback_map_hom (f : Y ⟶ X) {A B : Models P n b} (m : A ⟶ B) :
    ((modelPullback P n b f).map m).hom = (pullback f).map m.hom := rfl

/-- The unit component in Theorem 22.2a(1) retains the whole tensor table
comparison under the inclusion of models. -/
theorem model_unit_hom (A : Models P n b) :
    ((modelUnit P n b).hom.app A).hom = (unit A.obj).hom := rfl

/-- The inclusion identifies the two-stage comparison on models
with the original comparison on primitive tensors. -/
theorem model_comp_hom (f : Z ⟶ Y) (g : Y ⟶ X) (A : Models P n b) :
    ((modelComp P n b f g).hom.app A).hom = (composite f g A.obj).hom := rfl

/-- The target unit in Theorem 22.2a(1) commutes with pullback along
any scheme morphism after transporting the composite with the identity. -/
theorem model_map_unit (f : Y ⟶ X) (A : Models P n b) :
    (modelPullback P n b f).map ((modelUnit P n b).hom.app A) =
      (modelRebase P n (congrArg (· ≫ b) (Category.comp_id f))).map
        ((modelComp P n b f (𝟙 X)).hom.app A) ≫
      (modelTransport P n b (Category.comp_id f)).hom.app A := by
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, model_pullback_map_hom, model_unit_hom,
    model_rebase_map_hom, model_comp_hom, model_transport_hom]
  exact map_unit f A.obj

/-- The source unit in Theorem 22.2a(1) acts on each pulled-back model
by composition with the identity followed by transport. -/
theorem model_unit_pullback (f : Y ⟶ X) (A : Models P n b) :
    (modelUnit P n (f ≫ b)).hom.app ((modelPullback P n b f).obj A) =
      (modelRebase P n (congrArg (· ≫ b) (Category.id_comp f))).map
        ((modelComp P n b (𝟙 Y) f).hom.app A) ≫
      (modelTransport P n b (Category.id_comp f)).hom.app A := by
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, model_unit_hom, model_rebase_map_hom,
    model_comp_hom, model_transport_hom]
  exact unit_pullback f A.obj

/-- The two comparisons for three scheme maps in Theorem 22.2a(1)
agree on models over the base obtained by composing with `q ≫ f ≫ g`. -/
theorem model_associativity (q : W ⟶ Z) (f : Z ⟶ Y) (g : Y ⟶ X) (A : Models P n b) :
    (modelRebase P n (Category.assoc q (f ≫ g) b).symm).map
        ((modelPullback P n ((f ≫ g) ≫ b) q).map ((modelComp P n b f g).hom.app A)) ≫
      (modelComp P n b q (f ≫ g)).hom.app A =
    (modelRebase P n (congrArg (· ≫ b) (Category.assoc q f g))).map
        ((modelRebase P n (Category.assoc (q ≫ f) g b).symm).map
          ((modelComp P n (g ≫ b) q f).hom.app ((modelPullback P n b g).obj A))) ≫
      (modelRebase P n (congrArg (· ≫ b) (Category.assoc q f g))).map
        ((modelComp P n b (q ≫ f) g).hom.app A) ≫
      (modelTransport P n b (Category.assoc q f g)).hom.app A := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, model_rebase_map_hom,
    model_pullback_map_hom, model_comp_hom, model_transport_hom]
  exact associativity q f g A.obj

end SHIGURE.Reconstruction.ModuleSheaf.TensorTables
