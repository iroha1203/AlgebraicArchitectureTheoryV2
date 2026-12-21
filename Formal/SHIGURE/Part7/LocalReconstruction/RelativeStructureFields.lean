import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFields
import Formal.SHIGURE.Part7.LocalReconstruction.LocalExamples
import Formal.SHIGURE.Part1.NameOnlyModelReadout

/-! # Primitive endpoint structures before the Law tests (Setting 22.4)

## Implementation notes

Use Construction 22.1 with the empty list of required Laws on the original
signature. Its validity tests still enforce totality, agreement on constants
and the exact domain of each partial operation. Using the endpoint theory
itself here would already exclude some records of Definition 8.1. For a map,
keep the local graph with its forward preservation tests. The two identity
equations and the reverse graph are added only by `Fields.isomorphisms`.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Relative.Fields

open CategoryTheory Geometry

variable {σ : Signature.{u}} {A B : Structure σ}

/-- In the endpoint part of Theorem 22.5, return the map assembled by Theorem
22.2 to the specified structures using their primitive round trips. -/
private def mapOfTables (t : LocalModel.read A.emptyModel ⟶ LocalModel.read B.emptyModel) :
    A ⟶ B :=
  cast (congrArg₂ StructureMap (Primitive.assemble_read A) (Primitive.assemble_read B))
    (LocalModel.assembleHom t).hom

/-- The return to the original endpoints fixes all carrier values, so the
assembled map at a sort is exactly the unique output of that graph. -/
private theorem map_of_tables_apply
    (t : LocalModel.read A.emptyModel ⟶ LocalModel.read B.emptyModel) (s x) :
    (mapOfTables t).onSort s x = t.table.apply s x :=
  StructureMap.cast_onSort (Primitive.assemble_read A) (Primitive.assemble_read B)
    (LocalModel.assembleHom t).hom s x

/-- Setting 22.4 for arbitrary signatures. Both the structures and all
directed comparisons are read from primitive tables before admission. -/
def structures (σ : Signature.{u}) : Fields.{u+1,u,u} (Structure σ) where
  objects :=
    { Data := LocalModel σ.emptyTheory
      assemble :=
        { toFun := fun t => Primitive.assemble t.tables t.valid
          invFun := fun A => LocalModel.read A.emptyModel
          left_inv := fun t => LocalModel.ext_tables rfl
            (heq_of_eq (Primitive.read_assemble t.tables t.valid))
          right_inv := Primitive.assemble_read } }
  arrows A B :=
    { Data := LocalModel.read A.emptyModel ⟶ LocalModel.read B.emptyModel
      assemble :=
        { toFun := mapOfTables
          invFun := fun f => LocalModel.readHom (A := A.emptyModel) (B := B.emptyModel)
            (ObjectProperty.homMk f)
          left_inv := fun t => LocalModel.hom_ext fun s x =>
            (MapTable.apply_read _ s x).trans (map_of_tables_apply t s x)
          right_inv := fun f => StructureMap.ext fun s x =>
            (map_of_tables_apply _ s x).trans (MapTable.apply_read f.onSort s x) } }

/-- The endpoint tables in Setting 22.4 recover every primitive entry,
including negative graph and domain answers. -/
theorem structures_tables (t : (structures σ).objects.Data) :
    Primitive.read ((structures σ).objects.assemble t) = t.tables :=
  Primitive.read_assemble t.tables t.valid

/-- Any written endpoint Law can be tested later, on these same tables,
as required in the admission comparison (22.5). -/
theorem structures_law (t : (structures σ).objects.Data) (l : Law σ) :
    Primitive.satisfies t.tables l ↔ l.Holds ((structures σ).objects.assemble t) :=
  Primitive.satisfies_assemble t.tables t.valid l

/-- At fixed raw endpoints, reading one comparison slot is equivalent to
evaluating the recovered structure map at the given input. -/
theorem structures_graph (t : ((structures σ).arrows A B).Data) (s x y) :
    t.table.graph s x y ↔ (((structures σ).arrows A B).assemble t).onSort s x = y :=
  (t.table.graph_iff s x y).trans (by rw [← map_of_tables_apply]; rfl)

open GraphExamples

/-- The two-point endpoints of Construction 22.1 are both available before
testing the extra domain Law. Their primitive answers give opposite results. -/
theorem structures_law_test :
    (∃ t : (structures signature).objects.Data, Primitive.satisfies t.tables totalLaw) ∧
    (∃ t : (structures signature).objects.Data, ¬ Primitive.satisfies t.tables totalLaw) :=
  ⟨⟨(structures signature).objects.assemble.symm (data true), sequent_test.2.1⟩,
    ⟨(structures signature).objects.assemble.symm (data false), sequent_test.2.2⟩⟩

/-- The collapse has forward graph tables, while the opposite identity
fails domain preservation on the same underlying carriers. -/
theorem structures_graph_test :
    (∃ t : ((structures signature).arrows (data false) (data true)).Data,
      ∀ x, t.table.graph () x false) ∧
    ¬ ∃ t : ((structures signature).arrows (data true) (data false)).Data,
      ∀ x, t.table.graph () x x := by
  refine ⟨⟨((structures signature).arrows _ _).assemble.symm collapse, fun _ => rfl⟩, ?_⟩
  rintro ⟨t, h⟩
  exact reverse_identity_fails
    ⟨((structures signature).arrows _ _).assemble t, fun x => (structures_graph t () x x).mp (h x)⟩

end SHIGURE.Reconstruction.Relative.Fields
