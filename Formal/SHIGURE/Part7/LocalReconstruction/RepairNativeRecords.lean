import Formal.SHIGURE.Part7.LocalReconstruction.RepairNativeMaps
import Formal.SHIGURE.Part7.LocalReconstruction.RepairRuleComparison

/-! # Reading repair records before fixing the source (Theorem 22.5)

## Implementation notes

The local record category is the category of graph tables, with its
own tests on all regular inputs. Assemble its comparisons using the
pointed and equivariant graph equations before imposing either pullback.
For a fixed endpoint we need only the Hom bijection on native models.
This avoids any assumption on the size of arbitrary models of the
lifted theory that have no prescribed active carriers.
-/

noncomputable section

universe u v w t i j m n s r l o d

namespace SHIGURE.Reconstruction.RepairRule.Native

open CategoryTheory Quiver Ariadne

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}
  {L : Layout K} {S : Set L.Candidate} {I : Type l} {J : I → Type o} {W : Type d}

open ActionRule ActionData
attribute [local instance] ActionRule.output

variable (H : Frame K R)

/-- The whole active Hom comparison of (22.2) as a fully faithful functor. -/
def faithfulReading : (reading H).FullyFaithful where
  preimage {M N} := (homEquiv H M N).symm
  map_preimage {M N} := (homEquiv H M N).apply_symm_apply
  preimage_map {M N} := (homEquiv H M N).symm_apply_apply

/-- The two inverse active maps are reconstructed on the same active carriers. -/
def coreReading : (reading H).core.FullyFaithful where
  preimage f := ⟨(faithfulReading H).preimageIso f.iso⟩
  map_preimage f := Core.hom_ext ((faithfulReading H).map_preimage f.iso.hom)
  preimage_map f := Core.hom_ext ((faithfulReading H).preimage_map f.iso.hom)

variable (L : Layout K) (S : Set L.Candidate) (c : W ≃ (∀ i, J i))

/-- The original admissible record includes the entire parameter chart,
before adding the fixed-source mark and the singleton evaluation. -/
def records : Table H L S J ⥤ Adm H L S W where
  obj := Table.assemble c
  map {A B} := Table.homEquiv c A B
  map_id A := ObjectProperty.hom_ext _ (ActionRule.Comparison.ext (Table.id_apply A))
  map_comp f g := ObjectProperty.hom_ext _ (ActionRule.Comparison.ext (Table.comp_apply f g))

/-- All admissible comparisons are determined on their raw primitive entries. -/
def recordMaps : (records H L S c).FullyFaithful where
  preimage {A B} := (Table.homEquiv c A B).symm
  map_preimage {A B} := (Table.homEquiv c A B).apply_symm_apply
  preimage_map {A B} := (Table.homEquiv c A B).symm_apply_apply

/-- Assembly of records has the actual graph-reading inverse, retaining
the full shift label when a presentation has moved origins. -/
def equivalence : Table H L S J ≌ Adm H L S W :=
  CategoryTheory.Equivalence.mk (records H L S c)
    (ReadingFunctor.reading (recordMaps H L S c) (Table.read c) (Table.assemble_read c))
    (eqToIso (ReadingFunctor.assembly_reading (recordMaps H L S c) (Table.read c)
      (Table.assemble_read c) (Table.read_assemble c)).symm)
    (eqToIso (ReadingFunctor.reading_assembly (recordMaps H L S c) (Table.read c)
      (Table.assemble_read c)))

/-- Reading back a native record really queries every graph of its original operations. -/
theorem read_entry (A : Adm H L S W) (e : Edge V) (x : R.A e.1) (y : R.A e.2.1) :
    ((equivalence H L S c).inverse.obj A).ops.graph e x y ↔ A.obj.op e x = y := by
  change (Table.read c A).ops.graph e x y ↔ _
  rw [Table.assemble_graph c, Table.assemble_read]

/-- Source arrows are actual morphisms of the native local models, with both endpoints fixed. -/
def state (A : Table H L S J) :
    (reading H).obj (Active.initialModel H) ⟶ (reading H).obj A.valid.target :=
  (reading H).map A.valid.change

/-- The local state is unique even among all native comparison tables. -/
theorem state_unique (A : Table H L S J)
    (f : (reading H).obj (Active.initialModel H) ⟶ (reading H).obj A.valid.target) :
    f = state H L S A := by
  obtain ⟨g, rfl, _⟩ := unique_map H f
  exact congrArg (reading H).map ((Active.initialModelIsInitial H).hom_ext g A.valid.change)

end SHIGURE.Reconstruction.RepairRule.Native
