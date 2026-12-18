import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionStages
import Formal.SHIGURE.Part4.Ariadne.CellDiagramIntermediate
import Formal.SHIGURE.Part4.Ariadne.CellDiagramLemmas

/-! # Finite words in the exhaustion of Construction 13.4

Induction on the two path types of Setting 11.1 gives a common stage
for each word. No finiteness of the generating sets is needed.
-/

namespace SHIGURE.Exhaustion
open Ariadne
universe u v s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  (c : Cover K) {x y : V}

/-- Construction 13.4 for a path. Vertex coverage handles an empty
path even at an isolated vertex. Each extension needs just one new edge. -/
theorem Cover.exists_along (a : Quiver.Path x y) :
    ∃ i, x ∈ (c.part i).vertices ∧ y ∈ (c.part i).vertices ∧
      Along (c.part i).edges a := by
  induction a with
  | nil =>
    obtain ⟨i, hx⟩ := c.vertices x
    exact ⟨i, hx, hx, by simp [Along]⟩
  | cons a e ih =>
    obtain ⟨i, hx, _, ha⟩ := ih
    obtain ⟨j, he⟩ := c.edges ⟨_, _, e⟩
    have hi := c.inc (le_max_left i j)
    have hj := c.inc (le_max_right i j)
    refine ⟨max i j, hi.1 hx, hj.1 ((c.part j).edge _ he).2, ?_⟩
    exact ⟨ha.mono hi.2.1, hj.2.1 he⟩

variable {a b : Quiver.Path x y}

/-- To extend a prefix in Construction 13.4, retain the next face.
Its two contexts already occur in the current path in either orientation. -/
private theorem Cover.exists_inside (e : Step K.toFaces a b) (i : ℕ)
    (ha : Along (c.part i).edges a) :
    ∃ j, i ≤ j ∧ e.inside (c.part j).edges (c.part j).faces := by
  cases e
  all_goals
    rename_i f p q
    simp only [along_comp] at ha
    obtain ⟨j, hf⟩ := c.faces f
    have hi := c.inc (le_max_left i j)
    have hj := c.inc (le_max_right i j)
    refine ⟨max i j, le_max_left i j, ?_⟩
    exact ⟨hj.2.2.1 hf, ha.1.1.mono hi.2.1, ha.2.mono hi.2.1⟩

/-- Construction 13.4 for a finite rewrite sequence. A single closed
stage contains both vertices, both paths, and every contextual rewrite,
including the case of the empty script on a nonempty path. -/
theorem Cover.exists_during (d : Script K.toFaces a b) :
    ∃ i, x ∈ (c.part i).vertices ∧ y ∈ (c.part i).vertices ∧
      Along (c.part i).edges a ∧ Along (c.part i).edges b ∧
      During (c.part i).edges (c.part i).faces d := by
  induction d with
  | nil =>
    obtain ⟨i, hx, hy, ha⟩ := c.exists_along a
    exact ⟨i, hx, hy, ha, ha, by simp [During]⟩
  | cons d e ih =>
    obtain ⟨i, hx, hy, ha, hb, hd⟩ := ih
    obtain ⟨j, hij, he⟩ := c.exists_inside e i hb
    have h := c.inc hij
    refine ⟨j, h.1 hx, h.1 hy, ha.mono h.2.1, ((c.part j).step_paths (e := e) he).2, ?_⟩
    exact ⟨hd.mono h.2.1 h.2.2.1, he⟩

end SHIGURE.Exhaustion
