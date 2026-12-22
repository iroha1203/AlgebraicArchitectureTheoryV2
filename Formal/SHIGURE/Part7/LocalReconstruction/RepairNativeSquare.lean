import Formal.SHIGURE.Part7.LocalReconstruction.RepairNativeFiber
import Formal.SHIGURE.Part7.LocalReconstruction.RepairScopeInclusion

/-! # The comparison with actual repairs (Theorem 22.5)

## Implementation notes

Projecting the two local pullbacks to their graph tables computes the
original readout of every Chapter 8 solution. This is an equality of
functors because the graph and label charts are bijections before taking
any fiber. It identifies the composite to the tower on objects and on
all reidentifications. A label is used to supply the inverse direction
of Proposition 11.5a, never to define the forward functor.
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

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (c : W ≃ (∀ i, J i))

/-- Forget the fixed empty-source identification and the singleton witness,
retaining the labels and the full graphs of every operation and comparison. -/
def project : Local H L S c ⥤ Table H L S J where
  obj x := x.fst.fst
  map f := f.fst.fst
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The raw graph and label formats have an exact two-sided inverse on tables. -/
theorem records_inverse :
    records H L S c ⋙ (equivalence H L S c).inverse = 𝟭 _ :=
  ReadingFunctor.assembly_reading (recordMaps H L S c) (Table.read c)
    (Table.assemble_read c) (Table.read_assemble c)

/-- The graph readout through the native pullbacks is precisely the one
used for the comparison of Proposition 11.5a with all actual repairs. -/
theorem project_solutions :
    (solutions H L S c).functor ⋙ project H L S c = Table.fromFamily c H L S := by
  calc
    _ = (Table.fromFamily c H L S ⋙ Table.toFamily c H L S) ⋙
        forgetWitnesses H L S W ⋙ (equivalence H L S c).inverse := by
      rw [Table.fromFamily_toFamily, Functor.id_comp]
      rfl
    _ = Table.fromFamily c H L S ⋙ records H L S c ⋙ (equivalence H L S c).inverse := rfl
    _ = _ := by rw [records_inverse, Functor.comp_id]

/-- Each local graph table is recovered together with all of its comparisons. -/
theorem enter_project :
    Table.toFamily c H L S ⋙ (solutions H L S c).functor ⋙ project H L S c = 𝟭 _ := by
  rw [project_solutions, Table.toFamily_fromFamily]

/-- No extra automorphisms arise from the two projection witnesses. -/
theorem project_isEquivalence : (project H L S c).IsEquivalence := by
  letI : ((solutions H L S c).functor ⋙ project H L S c).IsEquivalence := by
    rw [project_solutions]
    exact (Table.familyEquivalence c H L S).isEquivalence_inverse
  exact Functor.isEquivalence_of_comp_left (solutions H L S c).functor (project H L S c)

/-- Actual lifts and actual reidentifications computed directly from local tables. -/
def physical : Local H L S c ⥤ Repair H L S := project H L S c ⋙ Table.toPhysical H L S J

/-- Native reconstruction, the Chapter 8 pullbacks and recovery in the tower
commute on the nose. The label only enters the inverse direction. -/
theorem physical_square (w : W) :
    (solutions H L S c).functor ⋙ physical H L S c =
      (ActionRule.toRepairs H L S w).functor := by
  change (solutions H L S c).functor ⋙ project H L S c ⋙ Table.toPhysical H L S J = _
  rw [← Functor.assoc, project_solutions, ← Table.toFamily_physical c H L S w,
    ← Functor.assoc, Table.fromFamily_toFamily, Functor.id_comp]

end SHIGURE.Reconstruction.RepairRule.Native
