import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafSelection
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainInclusionNames
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainOrder

/-! # Selecting submodule presentations on schemes in Theorem 22.2a(1)

## Implementation notes

Use the restriction of Setting 10.1 on the expanded signature. Selection
of just the original sorts would lose the maps on the domain sheaves.
Transporting restriction through the inverse readings gives both functor
squares. Forgetting the section tests identifies this construction with
selection of the actual tensor graphs on all objects and arrows.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open SHIGURE.TensorDomains (expanded expandedNames retain valid valid_retain)
open SHIGURE.Reconstruction.TensorDomains.Inclusions (rename)

variable {σ τ : Signature.{u}} (n : SignatureNames σ τ) (X : Scheme.{u})

/-- Restrict the presentations and their linear comparisons in Setting 10.1.
Validity of each retained frame and embedding follows from its original test. -/
def restriction : SHIGURE.TensorDomains.Model X τ ⥤ SHIGURE.TensorDomains.Model X σ :=
  (valid σ X).lift ((valid τ X).ι ⋙ retain n X) (fun A => valid_retain n A.obj A.property)

/-- The restricted model uses the same domain sheaves as the selected slots. -/
theorem restriction_obj (A : SHIGURE.TensorDomains.Model X τ) :
    (restriction n X).obj A = retained n A := rfl

/-- On every morphism the restriction keeps all selected auxiliary maps. -/
theorem restriction_map {A B : SHIGURE.TensorDomains.Model X τ} (f : A ⟶ B) :
    ((restriction n X).map f).hom = (retain n X).map f.hom := rfl

/-- Select all the graphs of the retained declarations, including their
domains and partial values, using the inverse reading of Theorem 22.2a(1). -/
def select : Tables X τ ⥤ Tables X σ :=
  assembly X τ ⋙ restriction n X ⋙ reading X σ

/-- Theorem 22.2a(1) for declaration restriction on general schemes.
Both reconstruction functors commute with selection on all comparisons. -/
theorem select_squares :
    reading X τ ⋙ select n X = restriction n X ⋙ reading X σ ∧
    select n X ⋙ assembly X σ = assembly X τ ⋙ restriction n X :=
  ⟨ReadingTransport.reading (categoryIso X τ) (categoryIso X σ) (restriction n X),
    ReadingTransport.assembly (categoryIso X τ) (categoryIso X σ) (restriction n X)⟩

/-- Assembling the selected table recovers precisely the retained model
used to compare the two inclusion Laws. -/
theorem select_assemble (A : Tables X τ) :
    (assembly X σ).obj ((select n X).obj A) = retained n ((assembly X τ).obj A) :=
  (Functor.congr_obj (select_squares n X).2 A).trans (restriction_obj n X _)

/-- Forgetting the section tests before assembly retains exactly the
original tensor functor on these objects and maps. -/
private theorem assembly_entries (σ : Signature.{u}) :
    (tests X σ).ι ⋙ TensorTables.assembly X (expanded σ) = assembly X σ ⋙ (valid σ X).ι :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

/-- On expanded diagrams restriction is the original change of names. -/
private theorem restriction_entries :
    restriction n X ⋙ (valid σ X).ι =
      (valid τ X).ι ⋙ quasiCoherentSchemeStructureRestrictionFunctor (expandedNames n) X :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

/-- The inverse reading on tensor tables allows functor equality to be
checked after assembly, avoiding separate transports of arrow endpoints. -/
private theorem cancel_assembly {C D E : Type (u + 1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    {F G : C ⥤ D} {A : D ⥤ E} {N : E ⥤ D}
    (back : A ⋙ N = 𝟭 D) (h : F ⋙ A = G ⋙ A) : F = G := by
  calc
    F = F ⋙ A ⋙ N := by rw [back, Functor.comp_id]
    _ = G ⋙ A ⋙ N := by rw [← Functor.assoc, h, Functor.assoc]
    _ = G := by rw [back, Functor.comp_id]

/-- Selection on the underlying tables is the selection of the expanded
names, including the symbols for the frame, embedding and partial value. -/
theorem select_entries :
    select n X ⋙ (tests X σ).ι =
      (tests X τ).ι ⋙ TensorTables.select (expandedNames n) X := by
  apply cancel_assembly (TensorTables.assembly_reading X (expanded σ))
  rw [Functor.assoc, assembly_entries, ← Functor.assoc, (select_squares n X).2,
    Functor.assoc, restriction_entries, Functor.assoc (tests X τ).ι,
    (TensorTables.select_squares (expandedNames n) X).2, ← Functor.assoc (tests X τ).ι,
    assembly_entries, Functor.assoc]

/-- Computation of the selected section tables on every object. -/
theorem select_obj (A : Tables X τ) :
    ((select n X).obj A).obj = (TensorTables.select (expandedNames n) X).obj A.obj :=
  Functor.congr_obj (select_entries n X) A

/-- Compare the two underlying maps of a commuting square of full
subcategories before specializing to the dependent tensor graphs. -/
private theorem underlying_map {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {P : ObjectProperty C} {Q : ObjectProperty D}
    {F : P.FullSubcategory ⥤ Q.FullSubcategory} {G : C ⥤ D}
    (h : F ⋙ Q.ι = P.ι ⋙ G) {A B : P.FullSubcategory} (f : A ⟶ B) :
    HEq (F.map f).hom (G.map f.hom) :=
  Functor.hcongr_hom h f

/-- Computation of the selected comparison on the full graph morphism. -/
theorem select_map {A B : Tables X τ} (m : A ⟶ B) :
    ((select n X).map m).hom = (TensorTables.select (expandedNames n) X).map m.hom :=
  eq_of_heq (underlying_map (select_entries n X) m)

/-- At each original or auxiliary sort the selected graph is the original
graph at its named sort. The endpoint tables agree by reconstruction. -/
theorem select_map_on_sort {A B : Tables X τ} (m : A ⟶ B) (s : (expanded σ).SortType) :
    HEq (((select n X).map m).hom.onSort s) (m.hom.onSort ((expandedNames n).onSort s)) := by
  rw [select_map]
  exact TensorTables.select_map (expandedNames n) X m.hom s

/-- Theorem 22.2a(1) for the local membership test of an inclusion Law.
The test on every open is preserved and reflected by naming its two slots. -/
theorem testsInclusion_select_iff (A : Tables X τ) (c : DomainLaws.Clause σ) :
    TestsInclusion ((select n X).obj A).obj c ↔ TestsInclusion A.obj (rename n c) := by
  rw [testsInclusion_iff, testsInclusion_iff, select_assemble]
  exact holds_retained_iff n ((assembly X τ).obj A) c

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
