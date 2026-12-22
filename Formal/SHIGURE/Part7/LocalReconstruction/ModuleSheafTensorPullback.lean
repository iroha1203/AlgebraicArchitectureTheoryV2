import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorMaps
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafPullback

/-! # Coefficient change for primitive tensor tables (Theorem 22.2a)

## Implementation notes

We read the pullback of the actual scheme structure. This includes the
finite-tensor comparison for each primitive operation, so the maps are
tested on all sections of the new scheme. On each sort the result is
exactly the earlier module construction, including its constraints.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.TensorTables

open AlgebraicGeometry CategoryTheory RealizationFamilies

variable {X Y Z : Scheme.{u}} {σ : Signature.{u}} {A B C : TensorTables X σ}

/-- The graph of the composite at a sort is the composite of the graphs. -/
theorem comp_onSort (m : A ⟶ B) (n : B ⟶ C) (s : σ.SortType) :
    (m ≫ n).onSort s = m.onSort s ≫ n.onSort s := rfl

/-- Transporting the endpoints of a structure arrow transports the
underlying module at each sort. -/
private theorem cast_onSort {M N : QuasiCoherentSchemeTensorStructure X σ}
    (h : M = N) (s : σ.SortType) :
    (eqToHom h).hom.onSort s =
      eqToHom (congrArg (fun E : QuasiCoherentSchemeTensorStructure X σ => E.obj.carrier s) h) := by
  subst N
  rfl

/-- Reading a structure comparison retains every graph of its carrier maps. -/
theorem reading_map_onSort {M N : QuasiCoherentSchemeTensorStructure X σ}
    (m : M ⟶ N) (s : σ.SortType) :
    ((reading X σ).map m).onSort s = (ModuleSheaf.reading X).map (m.hom.onSort s) := by
  have e : ((reading X σ).map m).onSort s =
      (ModuleSheaf.fullyFaithful X).preimage (X := (read M).carrier s) (Y := (read N).carrier s)
        ((eqToHom (assemble_read M)).hom.onSort s ≫ m.hom.onSort s ≫
          (eqToHom (assemble_read N).symm).hom.onSort s) := rfl
  rw [cast_onSort, cast_onSort] at e
  exact e

/-- Pull back all primitive operation graphs, quantities and comparisons. -/
def pullback (f : Y ⟶ X) : TensorTables X σ ⥤ TensorTables Y σ :=
  assembly X σ ⋙ schemeStructurePullbackFunctor f ⋙ reading Y σ

/-- The object on each sort has precisely the module section data obtained
by the module pullback. -/
theorem pullback_onSort (f : Y ⟶ X) (A : TensorTables X σ) (s : σ.SortType) :
    ((pullback f).obj A).carrier s = (ModuleSheaf.pullback f).obj (A.carrier s) := rfl

/-- An arbitrary comparison pulls back on each sort using its own graph. -/
theorem pullback_map_onSort (f : Y ⟶ X) (m : A ⟶ B) (s : σ.SortType) :
    ((pullback f).map m).onSort s = (ModuleSheaf.pullback f).map (m.onSort s) :=
  reading_map_onSort ((schemeStructurePullbackFunctor f).map ((assembly X σ).map m)) s

/-- The recovered operations are the actual tensor pullback operations. -/
theorem assemble_pullback (f : Y ⟶ X) (A : TensorTables X σ) :
    ((pullback f).obj A).assemble = schemeStructurePullback f A.assemble :=
  assemble_read _

/-- Comparison of primitive tables with the native structure pullback. -/
def comparison (f : Y ⟶ X) (A : TensorTables X σ) :
    ((pullback f).obj A).assemble ≅ schemeStructurePullback f A.assemble :=
  eqToIso (assemble_pullback f A)

/-- The forward comparison has the native comparison of each module. -/
theorem comparison_onSort (f : Y ⟶ X) (A : TensorTables X σ) (s : σ.SortType) :
    (comparison f A).hom.hom.onSort s = (ModuleSheaf.comparison f (A.carrier s)).hom :=
  cast_onSort (assemble_pullback f A) s

/-- The inverse comparison also retains the native inverse on modules. -/
theorem comparison_inv_onSort (f : Y ⟶ X) (A : TensorTables X σ) (s : σ.SortType) :
    (comparison f A).inv.hom.onSort s = (ModuleSheaf.comparison f (A.carrier s)).inv :=
  cast_onSort (assemble_pullback f A).symm s

/-- The identification of structures commutes with all comparisons. -/
theorem comparison_natural (f : Y ⟶ X) (m : A ⟶ B) :
    (assembly Y σ).map ((pullback f).map m) ≫ (comparison f B).hom =
      (comparison f A).hom ≫ (schemeStructurePullbackFunctor f).map ((assembly X σ).map m) := by
  have h := ReadingFunctor.map (fullyFaithful Y σ) read assemble_read
    ((schemeStructurePullbackFunctor f).map ((assembly X σ).map m))
  change (assembly Y σ).map ((pullback f).map m) =
    (comparison f A).hom ≫ (schemeStructurePullbackFunctor f).map ((assembly X σ).map m) ≫
      (comparison f B).inv at h
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The natural comparison for every change of test scheme. -/
def comparisonIso (f : Y ⟶ X) :
    pullback f ⋙ assembly Y σ ≅ assembly X σ ⋙ schemeStructurePullbackFunctor f :=
  NatIso.ofComponents (comparison f) (fun m => comparison_natural f m)

/-- The identity constraint restricted to the tables. -/
def unit (A : TensorTables X σ) : (pullback (𝟙 X)).obj A ≅ A :=
  (fullyFaithful X σ).preimageIso
    (comparison (𝟙 X) A ≪≫ (schemeStructurePullbackId X).app A.assemble)

/-- The comparison for two successive pullbacks. -/
def composite (f : Z ⟶ Y) (g : Y ⟶ X) (A : TensorTables X σ) :
    (pullback f).obj ((pullback g).obj A) ≅ (pullback (f ≫ g)).obj A :=
  (fullyFaithful Z σ).preimageIso
    (comparison f ((pullback g).obj A) ≪≫
      (schemeStructurePullbackFunctor f).mapIso (comparison g A) ≪≫
      (schemeStructurePullbackComp g f).app A.assemble ≪≫
      (comparison (f ≫ g) A).symm)

/-- The change in a table along equality of two scheme maps. -/
def transport {f g : Y ⟶ X} (h : f = g) (A : TensorTables X σ) :
    (pullback f).obj A ≅ (pullback g).obj A :=
  eqToIso (congrArg (fun u => (pullback u).obj A) h)

/-- The identity constraint on each sort is the module constraint. -/
theorem unit_onSort (A : TensorTables X σ) (s : σ.SortType) :
    (unit A).hom.onSort s = (ModuleSheaf.unit (A.carrier s)).hom := by
  change (ModuleSheaf.fullyFaithful X).preimage
    ((comparison (𝟙 X) A).hom.hom.onSort s ≫
      ((schemeStructurePullbackId X).hom.app A.assemble).hom.onSort s) = _
  rw [comparison_onSort, schemeStructurePullbackId_onSort]
  rfl

/-- Composition carries the same comparison as the individual carriers. -/
theorem composite_onSort (f : Z ⟶ Y) (g : Y ⟶ X) (A : TensorTables X σ) (s : σ.SortType) :
    (composite f g A).hom.onSort s = (ModuleSheaf.composite f g (A.carrier s)).hom := by
  change (ModuleSheaf.fullyFaithful Z).preimage
    ((comparison f ((pullback g).obj A)).hom.hom.onSort s ≫
      (Scheme.Modules.pullback f).map ((comparison g A).hom.hom.onSort s) ≫
      ((schemeStructurePullbackComp g f).hom.app A.assemble).hom.onSort s ≫
      (comparison (f ≫ g) A).inv.hom.onSort s) = _
  rw [comparison_onSort, comparison_onSort, schemeStructurePullbackComp_onSort,
    comparison_inv_onSort]
  rfl

/-- Transport of iterated pullbacks also agrees separately on each sort. -/
theorem transport_onSort {f g : Y ⟶ X} (h : f = g) (A : TensorTables X σ) (s : σ.SortType) :
    (transport h A).hom.onSort s = (ModuleSheaf.transport h (A.carrier s)).hom := by
  subst g
  rfl

/-- Both paths at the identity agree for every comparison. -/
theorem unit_natural (m : A ⟶ B) :
    (pullback (𝟙 X)).map m ≫ (unit B).hom = (unit A).hom ≫ m := by
  apply Hom.ext
  intro s
  simp only [comp_onSort, unit_onSort, pullback_map_onSort]
  exact ModuleSheaf.unit_natural (m.onSort s)

/-- The two-stage comparison is natural on structure-preserving arrows. -/
theorem composite_natural (f : Z ⟶ Y) (g : Y ⟶ X) (m : A ⟶ B) :
    (pullback f).map ((pullback g).map m) ≫ (composite f g B).hom =
      (composite f g A).hom ≫ (pullback (f ≫ g)).map m := by
  apply Hom.ext
  intro s
  simp only [comp_onSort, composite_onSort, pullback_map_onSort]
  exact ModuleSheaf.composite_natural f g (m.onSort s)

/-- The identity comparison of functors. -/
def unitIso (X : Scheme.{u}) (σ : Signature.{u}) :
    pullback (𝟙 X) ≅ 𝟭 (TensorTables X σ) :=
  NatIso.ofComponents unit (fun m => unit_natural m)

/-- The composition comparison of functors. -/
def compositeIso (f : Z ⟶ Y) (g : Y ⟶ X) :
    pullback (σ := σ) g ⋙ pullback f ≅ pullback (f ≫ g) :=
  NatIso.ofComponents (composite f g) (fun m => composite_natural f g m)

end SHIGURE.Reconstruction.ModuleSheaf.TensorTables
