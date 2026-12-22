import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafPullback
import Formal.SHIGURE.Part2.Schemes.ModulePullbackConstraints

/-! # Unit and three-stage comparisons on section tables (Theorem 22.2a)

## Implementation notes

Both unit paths and the two ways of composing three scheme arrows
are compared as actual morphisms of tables. Full faithfulness reduces the
equalities to those for the module pseudofunctor. In particular the final
change of parenthesization is the transport of the scheme composite.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory SchemeDescent

variable {X Y Z W : Scheme.{u}}

/-- Pulling back the unit constraint on the target gives the two-stage
comparison followed by the transport for the right identity of a scheme map. -/
theorem map_unit (f : Y ⟶ X) (A : Table X) :
    (pullback f).map (unit A).hom =
      (composite f (𝟙 X) A).hom ≫ (transport (Category.comp_id f) A).hom := by
  apply (fullyFaithful Y).map_injective
  apply (cancel_mono (comparison f A).hom).1
  rw [Functor.map_comp, Category.assoc, comparison_natural, transport_hom, composite_hom_assoc,
    unit_hom, Functor.map_comp, modulePullback_mapId_hom]

/-- Component form of the right unit of the module pseudofunctor. -/
private theorem native_unit (f : Y ⟶ X) (M : X.Modules) :
    (Scheme.Modules.pullbackId Y).hom.app ((Scheme.Modules.pullback f).obj M) =
      (Scheme.Modules.pullbackComp (𝟙 Y) f).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.id_comp f)).hom.app M := by
  have h := congrArg (fun η => η.app M) (Scheme.Modules.pseudofunctor_right_unitality f)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
  change (Scheme.Modules.pullbackComp (𝟙 Y) f).inv.app M ≫
    (Scheme.Modules.pullbackId Y).hom.app ((Scheme.Modules.pullback f).obj M) ≫
      𝟙 ((Scheme.Modules.pullback f).obj M) =
    (Scheme.Modules.pullbackCongr (Category.id_comp f)).hom.app M at h
  apply (cancel_epi ((Scheme.Modules.pullbackComp (𝟙 Y) f).inv.app M)).1
  rw [← Category.assoc, Iso.inv_hom_id_app,
    Category.id_comp ((Scheme.Modules.pullbackCongr (Category.id_comp f)).hom.app M)]
  exact (congrArg (fun m => (Scheme.Modules.pullbackComp (𝟙 Y) f).inv.app M ≫ m)
    (Category.comp_id ((Scheme.Modules.pullbackId Y).hom.app
      ((Scheme.Modules.pullback f).obj M))).symm).trans h

/-- The unit on the source of a scheme map satisfies the other unit law. -/
theorem unit_pullback (f : Y ⟶ X) (A : Table X) :
    (unit ((pullback f).obj A)).hom =
      (composite (𝟙 Y) f A).hom ≫ (transport (Category.id_comp f) A).hom := by
  apply (fullyFaithful Y).map_injective
  apply (cancel_mono (comparison f A).hom).1
  have h := (Scheme.Modules.pullbackId Y).hom.naturality (comparison f A).hom
  rw [Functor.id_map] at h
  rw [Functor.map_comp, Category.assoc, unit_hom_assoc, transport_hom, composite_hom_assoc,
    ← h, native_unit]

/-- The two paths for three coefficient changes agree on every section
and every entry of its comparison graph. -/
theorem associativity (q : W ⟶ Z) (f : Z ⟶ Y) (g : Y ⟶ X) (A : Table X) :
    (pullback q).map (composite f g A).hom ≫ (composite q (f ≫ g) A).hom =
      (composite q f ((pullback g).obj A)).hom ≫ (composite (q ≫ f) g A).hom ≫
        (transport (Category.assoc q f g) A).hom := by
  apply (fullyFaithful W).map_injective
  apply (cancel_mono (comparison (q ≫ f ≫ g) A).hom).1
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    Category.assoc, composite_hom, transport_hom, composite_hom_assoc, composite_hom_assoc,
    comparison_natural_assoc, ← Functor.map_comp_assoc, composite_hom,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    modulePullback_assoc_hom]
  have h := (Scheme.Modules.pullbackComp q f).hom.naturality_assoc (comparison g A).hom
    ((Scheme.Modules.pullbackComp (q ≫ f) g).hom.app (assemble A) ≫
      (Scheme.Modules.pullbackCongr (Category.assoc q f g)).hom.app (assemble A))
  rw [Functor.comp_map] at h
  rw [h]

end SHIGURE.Reconstruction.ModuleSheaf
