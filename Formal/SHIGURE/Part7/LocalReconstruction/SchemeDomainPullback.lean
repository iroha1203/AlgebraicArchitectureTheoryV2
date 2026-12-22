import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainReconstruction

/-! # Flat changes of scheme for local domain diagrams

## Implementation notes

Change all the carrier graphs and operations first. The monicity argument
of Part 4 then shows that the new section maps still pass the two tests.
On all morphisms the comparison with Part 4 is obtained by restricting
the natural comparison of tensor tables. The equality of structure maps
of schemes is kept in the coherence diagrams.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open SHIGURE.TensorDomains (expanded)

variable {X Y Z W : Scheme.{u}} {σ : Signature.{u}}

/-- Flatness preserves the inclusion test for every auxiliary domain. -/
theorem tests_pullback (f : Y ⟶ X) [Flat f] (A : Tables X σ) :
    tests Y σ ((TensorTables.pullback f).obj A.obj) := by
  rw [tests_iff, TensorTables.assemble_pullback]
  exact DomainCover.valid_pullback f A.obj.assemble ((tests_iff A.obj).mp A.property)

/-- Change every sort of the table, preserving its two section tests. -/
def pullback (f : Y ⟶ X) [Flat f] : Tables X σ ⥤ Tables Y σ where
  obj A := ⟨(TensorTables.pullback f).obj A.obj, tests_pullback f A⟩
  map m := ObjectProperty.homMk ((TensorTables.pullback f).map m.hom)
  map_id A := ObjectProperty.hom_ext _ ((TensorTables.pullback f).map_id A.obj)
  map_comp m p := ObjectProperty.hom_ext _ ((TensorTables.pullback f).map_comp m.hom p.hom)

/-- All tensor graphs, including the maps of the auxiliary domains,
are changed by the ordinary tensor pullback. -/
theorem pullback_obj (f : Y ⟶ X) [Flat f] (A : Tables X σ) :
    ((pullback f).obj A).obj = (TensorTables.pullback f).obj A.obj := rfl

/-- Every comparison of the changed diagrams is read on the original
tensor tables, including the auxiliary sorts. -/
theorem pullback_map (f : Y ⟶ X) [Flat f] {A B : Tables X σ} (m : A ⟶ B) :
    ((pullback f).map m).hom = (TensorTables.pullback f).map m.hom := rfl

/-- Assembly identifies a changed table with the original flat pullback. -/
def pullComparison (f : Y ⟶ X) [Flat f] :
    pullback f ⋙ assembly Y σ ≅ assembly X σ ⋙ DomainCover.pull σ f :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (TensorTables.comparison f A.obj))
    (fun m => ObjectProperty.hom_ext _ (TensorTables.comparison_natural f m.hom))

/-- The comparison is the canonical module identification on every sort. -/
theorem pullComparison_onSort (f : Y ⟶ X) [Flat f] (A : Tables X σ) (s : (expanded σ).SortType) :
    ((pullComparison f).hom.app A).hom.hom.onSort s =
      (ModuleSheaf.comparison f (A.obj.carrier s)).hom :=
  TensorTables.comparison_onSort f A.obj s

/-- Identity constraint on domain tables. -/
def unit (X : Scheme.{u}) (σ : Signature.{u}) :
    pullback (𝟙 X) ≅ 𝟭 (Tables X σ) :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (TensorTables.unit A.obj))
    (fun m => ObjectProperty.hom_ext _ (TensorTables.unit_natural m.hom))

/-- Composition constraint on domain tables. -/
def composite (f : Z ⟶ Y) (g : Y ⟶ X) [Flat f] [Flat g] :
    pullback (σ := σ) g ⋙ pullback f ≅ pullback (f ≫ g) :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (TensorTables.composite f g A.obj))
    (fun m => ObjectProperty.hom_ext _ (TensorTables.composite_natural f g m.hom))

/-- Identification for equal changes of scheme. -/
def transport {f g : Y ⟶ X} [Flat f] [Flat g] (h : f = g) (A : Tables X σ) :
    (pullback f).obj A ≅ (pullback g).obj A :=
  ObjectProperty.isoMk _ (TensorTables.transport h A.obj)

/-- Unit on the underlying tensor diagram. -/
theorem unit_hom (A : Tables X σ) :
    ((unit X σ).hom.app A).hom = (TensorTables.unit A.obj).hom := rfl

/-- The composition comparison on the underlying tensor diagram. -/
theorem composite_hom (f : Z ⟶ Y) (g : Y ⟶ X) [Flat f] [Flat g] (A : Tables X σ) :
    ((composite f g).hom.app A).hom = (TensorTables.composite f g A.obj).hom := rfl

/-- The tensor diagram retains the identification associated to the same equality. -/
theorem transport_hom {f g : Y ⟶ X} [Flat f] [Flat g] (h : f = g) (A : Tables X σ) :
    (transport h A).hom.hom = (TensorTables.transport h A.obj).hom := rfl

/-- Pulling back the identity agrees with the composition constraint. -/
theorem map_unit (f : Y ⟶ X) [Flat f] (A : Tables X σ) :
    (pullback f).map ((unit X σ).hom.app A) =
      (composite f (𝟙 X)).hom.app A ≫ (transport (Category.comp_id f) A).hom := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullback_map, unit_hom, composite_hom, transport_hom]
  exact TensorTables.map_unit f A.obj

/-- Applying the identity after pullback gives the other unit diagram. -/
theorem unit_pullback (f : Y ⟶ X) [Flat f] (A : Tables X σ) :
    (unit Y σ).hom.app ((pullback f).obj A) =
      (composite (𝟙 Y) f).hom.app A ≫ (transport (Category.id_comp f) A).hom := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, unit_hom, composite_hom, transport_hom,
    pullback_obj]
  exact TensorTables.unit_pullback f A.obj

/-- Both associations of three flat changes give the same arrow. -/
theorem associativity (q : W ⟶ Z) (f : Z ⟶ Y) (g : Y ⟶ X) [Flat q] [Flat f] [Flat g]
    (A : Tables X σ) :
    (pullback q).map ((composite f g).hom.app A) ≫ (composite q (f ≫ g)).hom.app A =
      (composite q f).hom.app ((pullback g).obj A) ≫ (composite (q ≫ f) g).hom.app A ≫
        (transport (Category.assoc q f g) A).hom := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullback_map, composite_hom, transport_hom,
    pullback_obj]
  exact TensorTables.associativity q f g A.obj

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
