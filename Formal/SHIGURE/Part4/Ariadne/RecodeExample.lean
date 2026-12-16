import Formal.SHIGURE.Part4.Ariadne.RecodeCover
import Formal.SHIGURE.Part4.Ariadne.UnifyTest

/-! # Comparing a repeated presentation and a single copy of the same cells -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Assembly Recode
universe u
variable (k : Type u) [Field k]

/-- Each original edge occurs in just one member of this cover. -/
def singleChart (i : Unit) : Chart k freeLayout (frame (1 : Multiplicative k)) := by
  letI := scalar_finite k
  exact members k (scalar_linear k) freeLayout (frame (1 : Multiplicative k))
    (fun _ h => False.elim h) cells_isFinite (fun _ : Unit => Closed.whole cells) i

/-- The new cover has just one chart and no overlap with other charts. -/
def oneCopy (S : Set freeLayout.Candidate) :
    Coding (Repair (frame (1 : Multiplicative k)) freeLayout S) (Glue (singleChart k) S) :=
  charts (singleChart k) (fun i j h => (h (Subsingleton.elim j i)).elim)
    ⟨fun _ => ⟨(), trivial⟩, fun _ => ⟨(), trivial⟩,
     fun _ => ⟨(), trivial⟩, fun _ => ⟨(), trivial⟩⟩ S

/-- The original two copies agree strictly. -/
def twoCopies (S : Set freeLayout.Candidate) :=
  charts (fun _ : Bool => repeatedChart k) (repeated_external k) (repeated_cover k).1.2 S

/-- After changing the cover, the first candidate still identifies the scalar,
so distinct original assignments cannot collapse onto one object. -/
theorem change_detect (a b : k) :
    let F := changeTo (twoCopies k Set.univ) (oneCopy k Set.univ)
    F.obj (repeatGlue k a) = F.obj (repeatGlue k b) ↔ a = b := by
  intro F
  constructor
  · intro h
    have hr := congrArg (oneCopy k Set.univ).get.obj h
    have eq := CategoryTheory.Functor.congr_obj
      (restore (twoCopies k Set.univ) (oneCopy k Set.univ))
    have ht := (eq (repeatGlue k a)).symm.trans (hr.trans (eq (repeatGlue k b)))
    exact (repeated_result k a false).1.symm.trans
      ((congrArg (fun A => scalarLabel k vertex (A.coord (loopName false))) ht).trans
        (repeated_result k b false).1)
  · rintro rfl
    rfl

end SHIGURE.Ariadne.ReferenceExample
