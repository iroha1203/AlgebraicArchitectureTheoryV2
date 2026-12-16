import Formal.SHIGURE.Part4.Ariadne.CellDiagramClosed

/-! # Intermediate paths stay in a closed piece in Construction 11.2 -/

namespace SHIGURE.Ariadne
open Quiver
universe u v w t
variable {V : Type u} [Quiver.{v} V] {s t' : V}

namespace Closed
variable {K : Cells V} (U : Closed K) {a b : Path s t'}

/-- For a single permitted application both paths lie in the part,
including all edges before and after the face. -/
theorem step_paths {e : Step K.toFaces a b} (h : e.inside U.edges U.faces) :
    Along U.edges a ∧ Along U.edges b := by
  cases e with
  | positive f p q =>
    obtain ⟨hf, hp, hq⟩ := h
    obtain ⟨_, _, hl, hr⟩ := U.face f hf
    simp only [along_comp]
    exact ⟨⟨⟨hp, hl⟩, hq⟩, ⟨hp, hr⟩, hq⟩
  | negative f p q =>
    obtain ⟨hf, hp, hq⟩ := h
    obtain ⟨_, _, hl, hr⟩ := U.face f hf
    simp only [along_comp]
    exact ⟨⟨⟨hp, hr⟩, hq⟩, ⟨hp, hl⟩, hq⟩

/-- Every prefix ending at an intermediate path has a retained target
when it starts inside and uses only retained steps. -/
theorem end_path {c : Script K.toFaces a b} (ha : Along U.edges a)
    (h : During U.edges U.faces c) : Along U.edges b := by
  cases c with
  | nil => exact ha
  | cons p e => exact (U.step_paths (e := e) h.2).2

/-- A concatenated script stays inside exactly when each segment does. -/
theorem during_comp {d : Path s t'} (c : Script K.toFaces a b) (r : Script K.toFaces b d) :
    During U.edges U.faces (@Path.comp _ (K.toFaces.steps s t') _ _ _ c r) ↔
      During U.edges U.faces c ∧ During U.edges U.faces r := by
  induction r with
  | nil => simp [During]
  | cons p e ih => simp only [Path.comp_cons, During, ih, and_assoc]

end Closed
end SHIGURE.Ariadne
