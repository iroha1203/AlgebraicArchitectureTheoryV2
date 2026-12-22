import Formal.SHIGURE.Part7.LocalReconstruction.RelativeExactModes
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphAffine
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorLaws

/-! # Recovering the maps of specified-rank realizations in Theorem 22.5

## Implementation notes

The affine and scheme entries of Definition 6.1 have fixed ranks and
written Laws. In Equation (22.5) their primitive graphs must also
determine each actual comparison and the particular identification at
a mark. Recover affine maps on all vectors and scheme maps on sections
over every open. Global sections alone need not distinguish sheaf maps.
No choice of a local basis enters the inverse comparison.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Relative.Modes

open CategoryTheory AlgebraicGeometry RealizationFamilies SchemeDescent TensorRealization

variable {k : Type u} [CommRing k] {σ : Signature.{u}}
    (P : AffineLawPresentation k σ) (n : σ.SortType → ℕ)

section Affine

variable {R : Type u} [CommRing R] (c : k →+* R)

/-- All written rank and Law conditions on the affine realization, before
the separate admissibility and comparison tests of the change problem. -/
def affine : ExactRow (AffineRealization P n c) :=
  ExactRow.ofIso (TensorGraphs.affineIso P n c)

variable {P n c} {A B : TensorGraphs.Affine P n c}

/-- The observed pair test at the specified rank is the actual sort action. -/
private theorem affine_action (f : A ⟶ B) (s) (x : (A.obj.carrier s).carrier)
    (y : (B.obj.carrier s).carrier) :
    (f.hom.onSort s).val.graph () x y ↔
      ((TensorGraphs.affineIso P n c).inv.toFunctor.map f).hom.onSort s x = y := by
  rw [FunctionGraph.mem_iff, TensorGraphs.affineIso_apply]

/-- Each affine table comparison gives a unique unrestricted model map
with exactly its recorded graph at every sort. -/
theorem affine_arrow (f : A ⟶ B) :
    let H := (TensorGraphs.affineIso P n c).inv.toFunctor
    ∃! g : H.obj A ⟶ H.obj B,
      ∀ s (x : (A.obj.carrier s).carrier) (y : (B.obj.carrier s).carrier),
        (f.hom.onSort s).val.graph () x y ↔ g.hom.onSort s x = y := by
  intro H
  refine ⟨H.map f, affine_action f, fun g h => ?_⟩
  apply ObjectProperty.hom_ext
  apply TensorStructure.Hom.ext
  exact funext fun s => LinearMap.ext fun x => (h s x _).mp ((affine_action f s x _).mpr rfl)

/-- A mark recovers an isomorphism of actual affine realizations, with
its prescribed action in both directions on every vector. -/
theorem affine_identification (i : A ≅ B) :
    let H := (TensorGraphs.affineIso P n c).inv.toFunctor
    ∃! j : H.obj A ≅ H.obj B,
      ∀ s (x : (A.obj.carrier s).carrier) (y : (B.obj.carrier s).carrier),
        ((i.hom.hom.onSort s).val.graph () x y ↔ j.hom.hom.onSort s x = y) ∧
        ((i.inv.hom.onSort s).val.graph () y x ↔ j.inv.hom.onSort s y = x) := by
  intro H
  refine ⟨H.mapIso i, fun s x y => ⟨affine_action i.hom s x y,
    affine_action i.inv s y x⟩, fun j h => ?_⟩
  exact Iso.ext ((affine_arrow i.hom).unique (fun s x y => (h s x y).1)
    (affine_action i.hom))

end Affine

section Schemes

variable {X : Scheme.{u}}

/-- The carrier category before any sort-specific rank test is made. -/
def modules (X : Scheme.{u}) : ExactRow X.Modules :=
  ExactRow.ofIso (ModuleSheaf.categoryIso X)

/-- The named table of all section graphs recovers one and only one
morphism of module sheaves, with no freeness assumption. -/
theorem module_arrow {A B : ModuleSheaf.Table X} (f : A ⟶ B) :
    ∃! g : ModuleSheaf.assemble A ⟶ ModuleSheaf.assemble B,
      ∀ (U : X.Opens) (x : A.carrier U) (y : B.carrier U),
        (f.val U).graph () x y ↔ g.app U x = y := by
  refine ⟨ModuleSheaf.assembleMap f, fun U x y =>
    (ModuleSheaf.assembleMap_iff f U x y).symm, fun g h => ?_⟩
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  exact (h U x _).mp ((ModuleSheaf.assembleMap_iff f U x _).mp rfl)

variable (b : X ⟶ Spec (CommRingCat.of k))

/-- Rank and both sorts of written Laws are imposed on the local
section tables before testing any change predicate. -/
def scheme : ExactRow (SchemeRealization P n b) :=
  ExactRow.ofIso (ModuleSheaf.TensorTables.modelIso P n b)

open ModuleSheaf.TensorTables

variable {P n b} {A B : Models P n b}

/-- Equality in every test graph gives equality of the actual linear maps,
including compatibility with the mathematical tensor operations. -/
theorem scheme_arrow (f : A ⟶ B) :
    let H := modelAssembly P n b
    ∃! g : H.obj A ⟶ H.obj B,
      ∀ s (U : X.Opens) (x : (A.obj.carrier s).carrier U) (y : (B.obj.carrier s).carrier U),
        ((f.hom.onSort s).val U).graph () x y ↔ (g.hom.onSort s).app U x = y := by
  intro H
  refine ⟨H.map f, fun s U x y =>
    (ModuleSheaf.assembleMap_iff (f.hom.onSort s) U x y).symm, fun g h => ?_⟩
  apply ObjectProperty.hom_ext
  exact SchemeTensorStructure.Hom.ext fun s => (module_arrow (f.hom.onSort s)).unique
    (h s) (fun U x y => (ModuleSheaf.assembleMap_iff (f.hom.onSort s) U x y).symm)

/-- The fixed part in Setting 22.4 recovers both actual inverse graphs on every open.
The isomorphism of scheme realizations is uniquely prescribed by these section tests. -/
theorem scheme_identification (i : A ≅ B) :
    let H := modelAssembly P n b
    ∃! j : H.obj A ≅ H.obj B,
      ∀ s (U : X.Opens) (x : (A.obj.carrier s).carrier U) (y : (B.obj.carrier s).carrier U),
        (((i.hom.hom.onSort s).val U).graph () x y ↔ (j.hom.hom.onSort s).app U x = y) ∧
        (((i.inv.hom.onSort s).val U).graph () y x ↔ (j.inv.hom.onSort s).app U y = x) := by
  intro H
  refine ⟨H.mapIso i, fun s U x y =>
    ⟨(ModuleSheaf.assembleMap_iff (i.hom.hom.onSort s) U x y).symm,
      (ModuleSheaf.assembleMap_iff (i.inv.hom.onSort s) U y x).symm⟩, fun j h => ?_⟩
  exact Iso.ext ((scheme_arrow i.hom).unique (fun s U x y => (h s U x y).1)
    (fun s U x y => (ModuleSheaf.assembleMap_iff (i.hom.hom.onSort s) U x y).symm))

end Schemes

end SHIGURE.Reconstruction.Relative.Modes
