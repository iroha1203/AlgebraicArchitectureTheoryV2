import Formal.SHIGURE.Part4.Ariadne.PinShapeScript

/-! # Support of the inherited paths and rewrites in Proposition 11.10 -/

namespace SHIGURE.Ariadne
open Quiver
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V] {W : Type w} [Quiver.{t} W]

namespace Substitute
variable (m : Substitute V W) (K : Cells.{u,v,r,s} V) (E : Faces.{w,t,i} W)
variable {x y : V} {a b : Path x y} {U : Set (Edge V)} {U' : Set (Edge W)}

/-- For the old paths of Proposition 11.10, checking the word assigned
to each retained edge suffices to control the support of `path`. -/
theorem along (h : ∀ e ∈ U, Along U' (m.edge e)) {p : Path x y} :
    Along U p → Along U' (m.path p) := by
  induction p with
  | nil => exact fun _ => True.intro
  | cons p e ih =>
    rw [path_cons, along_comp]
    exact fun hp => ⟨ih hp.1, h ⟨_, _, e⟩ hp.2⟩

/-- The path equalities used by `step` in Proposition 11.10 only
reindex a rewrite, leaving its face name and both contexts unchanged. -/
theorem inside_reindex {D : Faces.{w,t,j} W} (A : Set (Edge W)) (B : Set D.F)
    {x y : W} {a b c d : Path x y} (h : a = c) (h' : b = d) (e : Step D c d) :
    Step.inside A B (reindex h h' e) ↔ Step.inside A B e := by
  cases h
  cases h'
  rfl

/-- In either orientation, `step` uses an old face in Proposition 11.10.
The edge hypothesis applies separately to the prefix and suffix. -/
theorem inside (F : Set K.F) (h : ∀ e ∈ U, Along U' (m.edge e)) {e : Step K.toFaces a b} :
    Step.inside U F e → Step.inside U' (Sum.inl '' F) (m.step K E e) := by
  cases e <;> simp only [step_positive, step_negative, inside_reindex] <;>
    exact fun he => ⟨⟨_, he.1, rfl⟩, m.along h he.2.1, m.along h he.2.2⟩

/-- In Proposition 11.10, `script` carries each retained three-cell
script into the old faces using only the prescribed edge words. -/
theorem during (F : Set K.F) (h : ∀ e ∈ U, Along U' (m.edge e))
    {l : Script K.toFaces a b} :
    During U F l → During U' (Sum.inl '' F) (m.script K E l) := by
  induction l with
  | nil => exact fun _ => True.intro
  | cons _ e ih =>
    exact fun hl => ⟨ih hl.1, m.inside K E F h (e := e) hl.2⟩

end Substitute
end SHIGURE.Ariadne
