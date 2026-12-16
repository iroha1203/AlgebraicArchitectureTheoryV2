import Formal.SHIGURE.Part4.Ariadne.CellDiagramData
import Mathlib.Combinatorics.Quiver.SingleObj
import Mathlib.Data.Finite.Sigma

/-! # A finite presentation with a contextual round trip in Setting 11.1

## Implementation notes

The two edges of `SingleObj Bool` have the same endpoints. A list of
vertices would lose the distinction needed by the face. In travel order,
the upper script changes 001 to 011 and back, testing both contexts and
both orientations. The lower script stays at 001 throughout.
-/

namespace SHIGURE.Ariadne.CellExample
open Quiver

/-- The common endpoint of both named edges in Setting 11.1. -/
abbrev vertex := SingleObj.star Bool

/-- Each edge gives a one-step path, also used as a rewrite context. -/
def loop (b : Bool) : Path vertex vertex := Hom.toPath (SingleObj.toHom b)

/-- A single face whose sides differ only in the edge name. -/
def faces : Faces.{0,0,0} (SingleObj Bool) where
  F := Unit
  src _ := vertex
  tgt _ := vertex
  left _ := loop false
  right _ := loop true

/-- Place the selected edge between two fixed nonempty paths. -/
def word (b : Bool) : Path vertex vertex :=
  ((loop false).comp (loop b)).comp (loop true)

/-- The two consecutive applications share the intermediate path 011. -/
def roundTrip : Script faces (word false) (word false) :=
  letI := faces.steps vertex vertex
  let forward : word false ⟶ word true :=
    Step.positive (D := faces) () (loop false) (loop true)
  let backward : word true ⟶ word false :=
    Step.negative (D := faces) () (loop false) (loop true)
  (Path.nil.cons forward).cons backward

/-- The three-cell compares a round trip with the empty rewrite script. -/
def cells : Cells.{0,0,0,0} (SingleObj Bool) where
  toFaces := faces
  G := Unit
  start _ := vertex
  finish _ := vertex
  initial _ := word false
  final _ := word false
  upper _ := roundTrip
  lower _ := @Path.nil _ (faces.steps vertex vertex) (word false)

/-- Finiteness in Setting 11.1 counts the generators in all four degrees. -/
theorem cells_isFinite : cells.IsFinite where
  vertices := by change Finite Unit; infer_instance
  edges := by change Finite (Σ _ : Unit, Σ _ : Unit, Bool); infer_instance
  faces := by change Finite Unit; infer_instance
  triples := by change Finite Unit; infer_instance

/-- The face of this presentation retains the two parallel edge names. -/
theorem left_ne_right : cells.left () ≠ cells.right () := by
  intro h
  have e := congrArg (SingleObj.pathToList (x := vertex)) h
  change [false] = [true] at e
  cases e

/-- The two contexts preserve the distinction between the face sides. -/
theorem word_false_ne_word_true : word false ≠ word true := by
  intro h
  unfold word at h
  have e := (loop true).comp_injective_left h
  exact left_ne_right ((loop false).comp_injective_right e)

/-- The three-cell preserves the endpoints while comparing scripts of
different lengths. -/
theorem script_lengths :
    letI := cells.toFaces.steps (cells.start ()) (cells.finish ())
    (cells.upper ()).length = 2 ∧ (cells.lower ()).length = 0 :=
  ⟨rfl, rfl⟩

end SHIGURE.Ariadne.CellExample
