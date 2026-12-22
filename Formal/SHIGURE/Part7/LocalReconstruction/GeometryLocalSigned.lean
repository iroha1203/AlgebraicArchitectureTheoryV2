import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRowCategories
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedCategory

/-! # Reconstruction using the forward and return context functors (Example 22.2b)

## Implementation notes

An object supplies precisely the refined geometry answers. At each pair
of reconstructed endpoints the signed comparison formats test the
independent primitive graphs. The backward context map selects the
source of each chart comparison, so its graph composites have the
opposite order. The two existential composition formulas below apply
even if a context map identifies several isomorphic names. We express them
at the native endpoints, so that substituting the two realized endpoints
of `TablePresentation.composite_table` gives precisely the local formula.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

namespace TablePresentation

variable {C : Type u} [Category.{v} C] (P : TablePresentation C)

/-- The diagonal is encoded by the inverse reading of the native identity. -/
theorem identity_table (X : P.Object) :
    (𝟙 X : X ⟶ X) = (P.arrows (P.realize X) (P.realize X)).assemble.symm (𝟙 (P.realize X)) := rfl

/-- The table formula valid for every local composite, independent of whether
additional action slots have been requested. -/
theorem composite_table {X Y Z : P.Object} (a : X ⟶ Y) (b : Y ⟶ Z) :
    a ≫ b = (P.arrows (P.realize X) (P.realize Z)).assemble.symm
      ((P.arrows (P.realize X) (P.realize Y)).assemble a ≫
       (P.arrows (P.realize Y) (P.realize Z)).assemble b) := rfl

end TablePresentation

/-- The actual signed presentation, including the two direction-dependent row families. -/
def SignedRecord.presentation (m : Mode) (glue diagrams : Bool) (L : Type u) :
    TablePresentation (SignedRecord.{u,v} m glue diagrams L) :=
  ⟨SignedRecord.rows m glue diagrams L, SignedRecord.comparisons⟩

/-- A local object has no global functor data. All these data belong to comparisons. -/
abbrev LocalSigned (m : Mode) (glue diagrams : Bool) (L : Type u) :=
  (SignedRecord.presentation.{u,v} m glue diagrams L).Object

namespace SignedRecord

variable {m : Mode} {glue diagrams : Bool} {L : Type u}
  {X Y Z : SignedRecord.{u,v} m glue diagrams L}

/-- Both directional graphs of the table for an identity are diagonal. -/
theorem diagonal (X : SignedRecord.{u,v} m glue diagrams L)
    (i j : X.record.basic.names.Ctx) :
    let t := (comparisons X X).assemble.symm (𝟙 X)
    (t.val.2.1.1.1.1.graph () i j ↔ i = j) ∧ (t.val.2.2.1.1.graph () i j ↔ i = j) := by
  dsimp only
  rw [forward_slot, backward_slot, Equiv.apply_symm_apply]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The forward entries of the assembled composite use one intermediate name. -/
theorem forward_comp (a : (comparisons X Y).Data) (b : (comparisons Y Z).Data)
    (i : X.record.basic.names.Ctx) (k : Z.record.basic.names.Ctx) :
    let c := (comparisons X Z).assemble.symm
      ((comparisons X Y).assemble a ≫ (comparisons Y Z).assemble b)
    c.val.2.1.1.1.1.graph () i k ↔
      ∃ j, a.val.2.1.1.1.1.graph () i j ∧ b.val.2.1.1.1.1.graph () j k := by
  dsimp only
  simp only [forward_slot, Equiv.apply_symm_apply]
  exact ⟨fun h => ⟨_, rfl, h⟩, by
    rintro ⟨_, rfl, h⟩
    exact h⟩

/-- The return entries compose in the reverse order, including outside the forward image. -/
theorem backward_comp (a : (comparisons X Y).Data) (b : (comparisons Y Z).Data)
    (i : X.record.basic.names.Ctx) (k : Z.record.basic.names.Ctx) :
    let c := (comparisons X Z).assemble.symm
      ((comparisons X Y).assemble a ≫ (comparisons Y Z).assemble b)
    c.val.2.2.1.1.graph () k i ↔
      ∃ j, b.val.2.2.1.1.graph () k j ∧ a.val.2.2.1.1.graph () j i := by
  dsimp only
  simp only [backward_slot, Equiv.apply_symm_apply]
  exact ⟨fun h => ⟨_, rfl, h⟩, by
    rintro ⟨_, rfl, h⟩
    exact h⟩

end SignedRecord

namespace LocalSigned

variable {m : Mode} {glue diagrams : Bool} {L : Type u}

/-- Reconstruct the primitive signed object from its tables. -/
def realize (X : LocalSigned.{u,v} m glue diagrams L) : SignedRecord.{u,v} m glue diagrams L :=
  (SignedRecord.presentation m glue diagrams L).realize X

/-- Answer every object query. -/
def read (X : SignedRecord.{u,v} m glue diagrams L) : LocalSigned.{u,v} m glue diagrams L :=
  (SignedRecord.presentation m glue diagrams L).read X

/-- The componentwise recovery functor on the two sets of tables. -/
def assembly (m : Mode) (glue diagrams : Bool) (L : Type u) :
    LocalSigned.{u,v} m glue diagrams L ⥤ SignedRecord.{u,v} m glue diagrams L :=
  (SignedRecord.presentation m glue diagrams L).assembly

/-- The isomorphism between the native and local categories in both raw conventions. -/
def iso (m : Mode) (glue diagrams : Bool) (L : Type u) :
    Cat.of (SignedRecord.{u,v} m glue diagrams L) ≅ Cat.of (LocalSigned.{u,v} m glue diagrams L) :=
  (SignedRecord.presentation m glue diagrams L).iso

/-- The comparison bijection at two arbitrary native endpoints. -/
def homEquiv (X Y : SignedRecord.{u,v} m glue diagrams L) : (X ⟶ Y) ≃ (read X ⟶ read Y) :=
  (SignedRecord.presentation m glue diagrams L).homEquiv X Y

/-- Assembly recovers the original object and the intersection names. -/
theorem realize_read (X : SignedRecord.{u,v} m glue diagrams L) : realize (read X) = X :=
  (SignedRecord.presentation m glue diagrams L).realize_read X

/-- Reading an assembly preserves the original graph tables. -/
theorem read_realize (X : LocalSigned.{u,v} m glue diagrams L) : read (realize X) = X :=
  (SignedRecord.presentation m glue diagrams L).read_realize X

end LocalSigned

end SHIGURE.Reconstruction.Geometry
