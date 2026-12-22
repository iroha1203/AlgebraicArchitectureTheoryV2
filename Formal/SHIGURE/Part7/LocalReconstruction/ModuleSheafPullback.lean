import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafReconstruction

/-! # Pullback of section tables along scheme morphisms (Theorem 22.2a)

## Implementation notes

Pulling back the module assembled from the section data determines the
new tables, including sections on opens outside the inverse-image basis.
Each comparison below is characterized by its linear maps on the original
module sheaves. The comparison at an identity and at a composite retains
the identifications for pulling back module sheaves.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory

variable {X Y Z : Scheme.{u}}

/-- Pull back all the carriers and all their comparisons between tables. -/
def pullback (f : Y ⟶ X) : Table X ⥤ Table Y :=
  assembly X ⋙ Scheme.Modules.pullback f ⋙ reading Y

/-- Recover the native inverse image of a module from its pulled back table. -/
def comparison (f : Y ⟶ X) (A : Table X) :
    assemble ((pullback f).obj A) ≅ (Scheme.Modules.pullback f).obj (assemble A) :=
  eqToIso (assemble_read _)

/-- The identity constraint transported to tables. -/
def unit (A : Table X) : (pullback (𝟙 X)).obj A ≅ A :=
  (fullyFaithful X).preimageIso
    (comparison (𝟙 X) A ≪≫ (Scheme.Modules.pullbackId X).app (assemble A))

/-- The two-stage constraint transported to tables. -/
def composite (f : Z ⟶ Y) (g : Y ⟶ X) (A : Table X) :
    (pullback f).obj ((pullback g).obj A) ≅ (pullback (f ≫ g)).obj A :=
  (fullyFaithful Z).preimageIso
    (comparison f ((pullback g).obj A) ≪≫
      (Scheme.Modules.pullback f).mapIso (comparison g A) ≪≫
      (Scheme.Modules.pullbackComp f g).app (assemble A) ≪≫
      (comparison (f ≫ g) A).symm)

/-- Transport between equal scheme maps, used in the coherence equations. -/
def transport {f g : Y ⟶ X} (h : f = g) (A : Table X) :
    (pullback f).obj A ≅ (pullback g).obj A :=
  eqToIso (congrArg (fun u => (pullback u).obj A) h)

/-- The underlying object equality is the object round trip on the pulled
back module, with no flatness or separation assumption. -/
theorem assemble_pullback (f : Y ⟶ X) (A : Table X) :
    assemble ((pullback f).obj A) = (Scheme.Modules.pullback f).obj (assemble A) :=
  assemble_read _

/-- Reading a pulled back module directly gives the same section table. -/
theorem pullback_read (f : Y ⟶ X) (M : X.Modules) :
    (pullback f).obj (read M) = read ((Scheme.Modules.pullback f).obj M) :=
  congrArg (fun N => read ((Scheme.Modules.pullback f).obj N)) (assemble_read M)

/-- The comparison between the two pullbacks respects all morphisms. -/
@[reassoc]
theorem comparison_natural (f : Y ⟶ X) {A B : Table X} (g : A ⟶ B) :
    (assembly Y).map ((pullback f).map g) ≫ (comparison f B).hom =
      (comparison f A).hom ≫ (Scheme.Modules.pullback f).map ((assembly X).map g) := by
  have h := ReadingFunctor.map (fullyFaithful Y) read assemble_read
    ((Scheme.Modules.pullback f).map ((assembly X).map g))
  change (assembly Y).map ((pullback f).map g) =
    (comparison f A).hom ≫ (Scheme.Modules.pullback f).map ((assembly X).map g) ≫
      (comparison f B).inv at h
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The identification on section modules is natural in the whole table. -/
def comparisonIso (f : Y ⟶ X) :
    pullback f ⋙ assembly Y ≅ assembly X ⋙ Scheme.Modules.pullback f :=
  NatIso.ofComponents (comparison f) (fun g => comparison_natural f g)

/-- On every open, the pulled back output is the actual inverse-image
map of sections, including for non-invertible comparisons. -/
theorem pullback_map_apply (f : Y ⟶ X) {A B : Table X} (g : A ⟶ B)
    (U : Y.Opens) (x : ((pullback f).obj A).carrier U) :
    FunctionGraph.value (((pullback f).map g).val U) x =
      ((Scheme.Modules.pullback f).map (assembleMap g)).app U x :=
  reading_map_apply _ _ _

/-- Assembly identifies the unit constraint with the native pullback
constraint, after identifying the reconstructed source. -/
@[reassoc]
theorem unit_hom (A : Table X) :
    (assembly X).map (unit A).hom =
      (comparison (𝟙 X) A).hom ≫ (Scheme.Modules.pullbackId X).hom.app (assemble A) :=
  (fullyFaithful X).map_preimage _

/-- Assembly identifies the two-stage constraint with the actual composition
constraint of module sheaves. -/
@[reassoc]
theorem composite_hom (f : Z ⟶ Y) (g : Y ⟶ X) (A : Table X) :
    (assembly Z).map (composite f g A).hom ≫ (comparison (f ≫ g) A).hom =
      (comparison f ((pullback g).obj A)).hom ≫
      (Scheme.Modules.pullback f).map (comparison g A).hom ≫
      (Scheme.Modules.pullbackComp f g).hom.app (assemble A) := by
  unfold composite
  change (assembly Z).map ((fullyFaithful Z).preimage _) ≫ _ = _
  rw [(fullyFaithful Z).map_preimage]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The component for equal scheme arrows induces the same transport
as in the module pseudofunctor. -/
@[reassoc]
theorem transport_hom {f g : Y ⟶ X} (h : f = g) (A : Table X) :
    (assembly Y).map (transport h A).hom ≫ (comparison g A).hom =
      (comparison f A).hom ≫ (Scheme.Modules.pullbackCongr h).hom.app (assemble A) := by
  subst g
  change (assembly Y).map (𝟙 ((pullback f).obj A)) ≫ (comparison f A).hom =
    (comparison f A).hom ≫ 𝟙 _
  rw [(assembly Y).map_id, Category.id_comp, Category.comp_id]

/-- The identity constraint is natural for every comparison. -/
theorem unit_natural {A B : Table X} (t : A ⟶ B) :
    (pullback (𝟙 X)).map t ≫ (unit B).hom = (unit A).hom ≫ t := by
  apply (fullyFaithful X).map_injective
  rw [Functor.map_comp, Functor.map_comp, unit_hom, unit_hom_assoc, comparison_natural_assoc]
  exact congrArg (fun m => (comparison (𝟙 X) A).hom ≫ m)
    ((Scheme.Modules.pullbackId X).hom.naturality ((assembly X).map t))

/-- The unit comparison as an isomorphism of functors on tables. -/
def unitIso (X : Scheme.{u}) : pullback (𝟙 X) ≅ 𝟭 (Table X) :=
  NatIso.ofComponents unit (fun t => unit_natural t)

/-- Pullback in two stages agrees on maps under the same comparison. -/
theorem composite_natural (f : Z ⟶ Y) (g : Y ⟶ X) {A B : Table X} (t : A ⟶ B) :
    (pullback f).map ((pullback g).map t) ≫ (composite f g B).hom =
      (composite f g A).hom ≫ (pullback (f ≫ g)).map t := by
  apply (fullyFaithful Z).map_injective
  apply (cancel_mono (comparison (f ≫ g) B).hom).1
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    composite_hom, comparison_natural, composite_hom_assoc, comparison_natural_assoc,
    ← Functor.map_comp_assoc, comparison_natural, Functor.map_comp, Category.assoc]
  exact congrArg (fun m => (comparison f ((pullback g).obj A)).hom ≫
    (Scheme.Modules.pullback f).map (comparison g A).hom ≫ m)
      ((Scheme.Modules.pullbackComp f g).hom.naturality ((assembly X).map t))

/-- The two-stage comparison as an isomorphism of functors on tables. -/
def compositeIso (f : Z ⟶ Y) (g : Y ⟶ X) :
    pullback g ⋙ pullback f ≅ pullback (f ≫ g) :=
  NatIso.ofComponents (composite f g) (fun t => composite_natural f g t)

end SHIGURE.Reconstruction.ModuleSheaf
