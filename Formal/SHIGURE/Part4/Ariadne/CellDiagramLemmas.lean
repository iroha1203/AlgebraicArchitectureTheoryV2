import Formal.SHIGURE.Part4.Ariadne.CellDiagramSupport

/-! # Path and rewrite support on overlaps in Construction 11.2

For an overlap of closed parts, test each named edge and each face
application in both parts. Inclusion is the case in which the overlap
equals the smaller part.
-/

namespace SHIGURE.Ariadne
open Quiver
universe u v w t
variable {V : Type u} [Quiver.{v} V] {s t' : V}

/-- The `Along` test on an overlap checks the two edge sets of
Construction 11.2 separately, even for paths with repeated edges. -/
theorem along_inter (E E' : Set (Edge V)) (a : Path s t') :
    Along (E ∩ E') a ↔ Along E a ∧ Along E' a := by
  induction a with
  | nil => simp [Along]
  | cons p e ih =>
    simp only [Along, ih, Set.mem_inter_iff]
    exact and_and_and_comm

variable {D : Faces.{u,v,w} V} {a b : Path s t'}

/-- In either orientation of Setting 11.1, `Step.inside` checks the
face name and both contexts on the overlap. -/
private theorem step_inside_inter (E E' : Set (Edge V)) (F F' : Set D.F) (e : Step D a b) :
    Step.inside (E ∩ E') (F ∩ F') e ↔ Step.inside E F e ∧ Step.inside E' F' e := by
  cases e <;> simp only [Step.inside, Set.mem_inter_iff, along_inter,
    and_assoc, and_left_comm]

/-- The `During` test for a three-cell boundary in Construction 11.2
preserves both the face and context requirements on an overlap. -/
theorem during_inter (E E' : Set (Edge V)) (F F' : Set D.F) (c : Script D a b) :
    During (E ∩ E') (F ∩ F') c ↔ During E F c ∧ During E' F' c := by
  induction c with
  | nil => simp [During]
  | cons p e ih =>
    simp only [During, ih, step_inside_inter]
    exact and_and_and_comm

variable {E E' : Set (Edge V)} {F F' : Set D.F} {c : Script D a b}

/-- Edge inclusion in Construction 11.2 preserves `Along` for each
boundary path of a retained cell. -/
theorem Along.mono (h : Along E a) (i : E ⊆ E') : Along E' a := by
  have h' : Along (E ∩ E') a := by rw [Set.inter_eq_left.mpr i]; exact h
  exact ((along_inter E E' a).mp h').2

/-- Edge and face inclusion in Construction 11.2 preserve `During`
for each rewrite sequence of a retained three-cell. -/
theorem During.mono (h : During E F c) (i : E ⊆ E') (j : F ⊆ F') : During E' F' c := by
  have h' : During (E ∩ E') (F ∩ F') c := by
    rw [Set.inter_eq_left.mpr i, Set.inter_eq_left.mpr j]
    exact h
  exact ((during_inter E E' F F' c).mp h').2

end SHIGURE.Ariadne
