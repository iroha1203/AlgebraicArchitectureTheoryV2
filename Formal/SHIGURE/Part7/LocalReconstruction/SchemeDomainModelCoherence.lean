import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainModelPullback

/-! # Coherence for flat changes with both kinds of Law

## Implementation notes

The base for the coefficient equations is part of the type of a model.
Reindex this base before comparing parallel maps. The underlying diagram
does not depend on the test certificate, so its identity and composition
equations prove the equations for the Law models by faithfulness.
-/

noncomputable section
universe u w

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open SHIGURE.TensorDomains (expanded)

variable {X Y Z W : Scheme.{u}} {k : Type u} [CommRing k] {σ : Signature.{u}} {I : Type w}
  (P : AffineLawPresentation k (expanded σ)) (L : I → DomainLaws.Clause σ)
  (b : X ⟶ Spec (CommRingCat.of k))

/-- Transport of the model pullback for Theorem 22.2a(1). Postcomposition
with the given structure map identifies the bases of the two functors. -/
noncomputable def modelTransport {f g : Y ⟶ X} [Flat f] [Flat g] (h : f = g) :
    modelPullback P L b f ⋙ modelRebase P L (congrArg (· ≫ b) h) ≅ modelPullback P L b g := by
  subst g
  exact Iso.refl _

/-- The inclusion of models takes the transport component to the canonical
identification of the two pullbacks of the underlying domain table. -/
theorem model_transport_hom {f g : Y ⟶ X} [Flat f] [Flat g] (h : f = g) (A : Models P L b) :
    ((modelTransport P L b h).hom.app A).hom = (transport h A.obj).hom := by
  subst g
  rfl

/-- Reindexing the Law tests along equal base maps keeps every comparison
of tables, as used in the pullback diagrams of Theorem 22.2a(1). -/
theorem model_rebase_map_hom {a c : X ⟶ Spec (CommRingCat.of k)} (h : a = c)
    {A B : Models P L a} (m : A ⟶ B) :
    ((modelRebase P L h).map m).hom = m.hom := rfl

/-- Pulling back a model changes the complete diagram before testing it. -/
theorem model_pullback_obj (f : Y ⟶ X) [Flat f] (A : Models P L b) :
    ((modelPullback P L b f).obj A).obj = (pullback f).obj A.obj := rfl

/-- The inclusion identifies pullback of an arbitrary model comparison
with the domain table functor on that comparison. -/
theorem model_pullback_map_hom (f : Y ⟶ X) [Flat f] {A B : Models P L b} (m : A ⟶ B) :
    ((modelPullback P L b f).map m).hom = (pullback f).map m.hom := rfl

/-- The unit component in Theorem 22.2a(1) retains the whole domain table
comparison under the inclusion of models. -/
theorem model_unit_hom (A : Models P L b) :
    ((modelUnit P L b).hom.app A).hom = (unit X σ).hom.app A.obj := rfl

/-- The inclusion identifies the two-stage comparison on models
with the original comparison on the expanded signature. -/
theorem model_comp_hom (f : Z ⟶ Y) (g : Y ⟶ X) [Flat f] [Flat g] (A : Models P L b) :
    ((modelComp P L b f g).hom.app A).hom = (composite f g).hom.app A.obj := rfl

/-- The target unit in Theorem 22.2a(1) commutes with pullback along
any flat scheme morphism after transporting the composite with the identity. -/
theorem model_map_unit (f : Y ⟶ X) [Flat f] (A : Models P L b) :
    (modelPullback P L b f).map ((modelUnit P L b).hom.app A) =
      (modelRebase P L (congrArg (· ≫ b) (Category.comp_id f))).map
        ((modelComp P L b f (𝟙 X)).hom.app A) ≫
      (modelTransport P L b (Category.comp_id f)).hom.app A := by
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, model_pullback_map_hom, model_unit_hom,
    model_rebase_map_hom, model_comp_hom, model_transport_hom]
  exact map_unit f A.obj

/-- The source unit in Theorem 22.2a(1) acts on each pulled-back model
by composition with the identity followed by transport. -/
theorem model_unit_pullback (f : Y ⟶ X) [Flat f] (A : Models P L b) :
    (modelUnit P L (f ≫ b)).hom.app ((modelPullback P L b f).obj A) =
      (modelRebase P L (congrArg (· ≫ b) (Category.id_comp f))).map
        ((modelComp P L b (𝟙 Y) f).hom.app A) ≫
      (modelTransport P L b (Category.id_comp f)).hom.app A := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, model_unit_hom, model_rebase_map_hom,
    model_comp_hom, model_transport_hom, model_pullback_obj]
  exact unit_pullback f A.obj

/-- The two comparisons for three flat scheme maps in Theorem 22.2a(1)
agree on models over the base obtained by composing with `q ≫ f ≫ g`. -/
theorem model_associativity (q : W ⟶ Z) (f : Z ⟶ Y) (g : Y ⟶ X)
    [Flat q] [Flat f] [Flat g] (A : Models P L b) :
    (modelRebase P L (Category.assoc q (f ≫ g) b).symm).map
        ((modelPullback P L ((f ≫ g) ≫ b) q).map ((modelComp P L b f g).hom.app A)) ≫
      (modelComp P L b q (f ≫ g)).hom.app A =
    (modelRebase P L (congrArg (· ≫ b) (Category.assoc q f g))).map
        ((modelRebase P L (Category.assoc (q ≫ f) g b).symm).map
          ((modelComp P L (g ≫ b) q f).hom.app ((modelPullback P L b g).obj A))) ≫
      (modelRebase P L (congrArg (· ≫ b) (Category.assoc q f g))).map
        ((modelComp P L b (q ≫ f) g).hom.app A) ≫
      (modelTransport P L b (Category.assoc q f g)).hom.app A := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, model_rebase_map_hom,
    model_pullback_map_hom, model_comp_hom, model_transport_hom, model_pullback_obj]
  exact associativity q f g A.obj

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
