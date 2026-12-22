import Formal.SHIGURE.Part2.Families.DeclarationLawRestriction
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingComparisons

/-! # Selecting tensor declarations on the section tables of Theorem 22.2a(1)

## Implementation notes

Reindexing the family of modules alone would miss the input transports
of operations. Use the actual restriction of Chapter 6, then check the
result on every open and every carrier map. Composition of transports
cancels the middle reconstruction, so the native comparison with pullback
can be used without a semantic preservation assumption.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.TensorTables

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

variable {σ τ : Signature.{u}} (i : SignatureNames σ τ) (X : Scheme.{u})

/-- Select the indicated sheaf declarations on objects and all graph maps. -/
def select : TensorTables X τ ⥤ TensorTables X σ :=
  assembly X τ ⋙ quasiCoherentSchemeStructureRestrictionFunctor i X ⋙ reading X σ

/-- Both reconstruction functors commute with selection of primitive names. -/
theorem select_squares :
    reading X τ ⋙ select i X =
      quasiCoherentSchemeStructureRestrictionFunctor i X ⋙ reading X σ ∧
    select i X ⋙ assembly X σ =
      assembly X τ ⋙ quasiCoherentSchemeStructureRestrictionFunctor i X :=
  ⟨ReadingTransport.reading (categoryIso X τ) (categoryIso X σ) _,
    ReadingTransport.assembly (categoryIso X τ) (categoryIso X σ) _⟩

/-- Assembly of a selected object restricts the actual sheaf operations. -/
theorem select_assemble (A : TensorTables X τ) :
    ((select i X).obj A).assemble =
      (quasiCoherentSchemeStructureRestrictionFunctor i X).obj A.assemble :=
  assemble_read _

/-- Cancelling assembly before selection avoids unfolding all the operations
when comparing the two endpoints of a carrier graph. -/
private theorem cancel_carrier {C D : Table X} (g : C ⟶ D) :
    HEq ((ModuleSheaf.reading X).map ((ModuleSheaf.assembly X).map g)) g := by
  change HEq ((ModuleSheaf.assembly X ⋙ ModuleSheaf.reading X).map g) g
  rw [ModuleSheaf.assembly_reading]
  rfl

/-- Read the restricted sheaf morphism at a single retained sort. -/
private theorem read_selected {M N : QuasiCoherentSchemeTensorStructure X τ}
    (t : M ⟶ N) (s : σ.SortType) :
    ((reading X σ).map ((quasiCoherentSchemeStructureRestrictionFunctor i X).map t)).onSort s =
      (ModuleSheaf.reading X).map (t.hom.onSort (i.onSort s)) :=
  reading_map_onSort _ _

/-- The restriction acts on the graph of each comparison at its actual sort. -/
theorem select_map {A B : TensorTables X τ} (m : A ⟶ B) (s : σ.SortType) :
    HEq (((select i X).map m).onSort s) (m.onSort (i.onSort s)) :=
  HEq.trans (heq_of_eq (read_selected i X ((assembly X τ).map m) s))
    (cancel_carrier X (m.onSort (i.onSort s)))

/-- On each open the assembled graphs use exactly the selected
operations and quantities with the original ordered inputs. -/
theorem select_onOpen (A : TensorTables X τ) (U : X.Opens) :
    (((select i X).obj A).onOpen U).assemble = (A.onOpen U).assemble.restrict i := by
  rw [onOpen_assemble, onOpen_assemble]
  change sectionsStructure ((select i X).obj A).assemble.obj U = _
  rw [select_assemble]
  exact sectionsStructure_restriction i A.structureData U

variable {X Y : Scheme.{u}}

/-- Selection and pullback agree up to the native comparison transported
to the tables, naturally in all maps of the larger signature. -/
def selectPullback (f : Y ⟶ X) :
    select i X ⋙ pullback f ≅ pullback f ⋙ select i Y :=
  ReadingTransport.compare (categoryIso X τ) (categoryIso Y σ)
    (schemeStructureRestrictionPullbackIso i f)
    (ReadingTransport.transport_comp (categoryIso X τ) (categoryIso X σ) (categoryIso Y σ)
      (quasiCoherentSchemeStructureRestrictionFunctor i X) (schemeStructurePullbackFunctor f))
    (ReadingTransport.transport_comp (categoryIso X τ) (categoryIso Y τ) (categoryIso Y σ)
      (schemeStructurePullbackFunctor f) (quasiCoherentSchemeStructureRestrictionFunctor i Y))

/-- The natural comparison is identified by assembly with the Chapter 6 square. -/
theorem selectPullback_assembly (f : Y ⟶ X) :
    HEq (Functor.isoWhiskerRight (selectPullback i f) (assembly Y σ))
      (Functor.isoWhiskerLeft (assembly X τ) (schemeStructureRestrictionPullbackIso i f)) :=
  ReadingTransport.assembly_compare (categoryIso X τ) (categoryIso Y σ)
    (schemeStructureRestrictionPullbackIso i f)
    (ReadingTransport.transport_comp (categoryIso X τ) (categoryIso X σ) (categoryIso Y σ)
      (quasiCoherentSchemeStructureRestrictionFunctor i X) (schemeStructurePullbackFunctor f))
    (ReadingTransport.transport_comp (categoryIso X τ) (categoryIso Y τ) (categoryIso Y σ)
      (schemeStructurePullbackFunctor f) (quasiCoherentSchemeStructureRestrictionFunctor i Y))

end SHIGURE.Reconstruction.ModuleSheaf.TensorTables
