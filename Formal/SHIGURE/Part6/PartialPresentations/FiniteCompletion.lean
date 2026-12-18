import Formal.SHIGURE.Part6.PartialPresentations.FiniteWorld
import Formal.SHIGURE.Part6.PartialPresentations.TableTest
import Formal.SHIGURE.Part6.PartialPresentations.MinimalInconsistency

/-! # Complete finite table algorithms for Theorem 18.3

For a general structural constraint, the input decision is local to a
single proposed world. For a finite list of records we need this input
only for the background: the procedure itself checks all active records
and names a failed test for each rejected world.
-/

namespace SHIGURE.Observation

universe u v
variable {σ : Signature.{u}} {F : Frame σ}

/-- A negative table, including coverage even when there are no candidates. -/
structure Rejections (P : Presentation F) where
  /-- Every row was checked against the given presentation. -/
  rows : List {w // w ∉ P.Comp}
  /-- No possible structure and assignment was omitted. -/
  complete : ∀ w, w ∈ rows.map Subtype.val

/-- An exhaustive failed table contradicts the existence of a completion. -/
theorem Rejections.impossible {P : Presentation F} (t : Rejections P) :
    ¬ P.Comp.Nonempty := by
  rintro ⟨w, hw⟩
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp (t.complete w)
  exact x.property hw

/-- Enumerate all candidates and return the first completion or all failed rows. -/
def Presentation.search (P : Presentation F) (d : F.FiniteData)
    (test : DecidablePred (· ∈ P.Comp)) : Check P (Rejections P) :=
  let xs := d.worlds.values
  match h : xs.find? (fun w => @decide _ (test w)) with
  | some w => .found ⟨w, by simpa using List.find?_some h⟩
  | none =>
    have bad : ∀ w ∈ xs, w ∉ P.Comp := by
      intro w hw
      simpa using List.find?_eq_none.mp h w hw
    let table : Rejections P := ⟨xs.attachWith (· ∉ P.Comp) bad, by
      simpa using d.worlds.complete⟩
    .failed table table.impossible

/-- An occupied input of a total operation with empty output excludes every world. -/
theorem empty_output (P : Presentation F) (f : σ.Total)
    (x : Assignment F.carrier (σ.totalArity f).inputs)
    (h : IsEmpty (F.carrier (σ.totalArity f).output)) : ¬ P.Comp.Nonempty :=
  fun ⟨w, _⟩ => h.false (w.total f x)

/-- Compute the finite family test from the individual symbol and carrier lists. -/
def Family.finiteTest {ι : Type v} [DecidableEq ι] (D : Family F ι) (d : F.FiniteData)
    (labels : Enumeration ι) (bg : DecidablePred (· ∈ D.background)) : D.Test D.TableFailure :=
  letI := d.carrierEq
  D.tableTest d.worlds.values d.worlds.complete labels.values labels.complete bg

/-- Run the deletion procedure with no oracle for consistency or for matching entries. -/
def Family.finiteCore {ι : Type v} [DecidableEq ι] (D : Family F ι) (d : F.FiniteData)
    (labels : Enumeration ι) (bg : DecidablePred (· ∈ D.background))
    (h : ¬ (D.select labels.values.toFinset).Comp.Nonempty) :=
  minimize (D.finiteTest d labels bg) labels.values h

end SHIGURE.Observation
