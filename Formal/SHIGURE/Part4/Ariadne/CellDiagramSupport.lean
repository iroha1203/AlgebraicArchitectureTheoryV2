import Formal.SHIGURE.Part4.Ariadne.CellDiagramData
import Mathlib.Data.Set.Basic

/-! # Support of paths and rewrites in Construction 11.2

## Implementation notes

Use predicates on named edges and faces, rather than a list of visited
vertices. In a closed part the endpoints of a retained edge must also be
retained. Endpoints of a face or three-cell are required separately to
cover empty paths. Keeping both contexts makes the support check useful
also for the suffix transport in the second differential.
-/

namespace SHIGURE.Ariadne
open Quiver
universe u v w t
variable {V : Type u} [Quiver.{v} V] {s t' : V}

/-- Every edge of a path is retained. -/
def Along (E : Set (Edge V)) {s : V} : ∀ {t : V}, Path s t → Prop
  | _, .nil => True
  | _, .cons p e => Along E p ∧ (⟨_, _, e⟩ : Edge V) ∈ E

/-- Concatenation neither adds nor loses an edge requirement. -/
theorem along_comp (E : Set (Edge V)) {x y z : V} (p : Path x y) (q : Path y z) :
    Along E (p.comp q) ↔ Along E p ∧ Along E q := by
  induction q with
  | nil => simp [Along]
  | cons q e ih => simp only [Path.comp_cons, Along, ih, and_assoc]

variable {D : Faces V} {a b : Path s t'}

/-- A step needs its named face and the edges of both contexts. -/
def Step.inside (E : Set (Edge V)) (F : Set D.F) : Step D a b → Prop
  | .positive f p q => f ∈ F ∧ Along E p ∧ Along E q
  | .negative f p q => f ∈ F ∧ Along E p ∧ Along E q

/-- Keep all rewrite steps, including both orientations of every face. -/
def During (E : Set (Edge V)) (F : Set D.F) {a : Path s t'} :
    ∀ {b : Path s t'}, Script D a b → Prop
  | _, @Path.nil _ .(D.steps s t') _ => True
  | _, @Path.cons _ .(D.steps s t') _ _ _ p e => During E F p ∧ Step.inside (D := D) E F e

end SHIGURE.Ariadne
