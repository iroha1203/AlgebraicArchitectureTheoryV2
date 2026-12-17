import Formal.SHIGURE.Part4.Ariadne.PinShapePath

/-! # Adjoining comparison faces in Proposition 11.10 -/

namespace SHIGURE.Ariadne
open Quiver
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V] {W : Type w} [Quiver.{t} W]

namespace Substitute
variable (m : Substitute V W) (K : Cells.{u,v,r,s} V) (E : Faces.{w,t,i} W)
variable {x y z : V} {a b : Path x y}

/-- Adjoin exactly the named new faces to the substituted old ones. -/
def faces : Faces W where
  F := K.F ⊕ E.F
  src := Sum.elim (m.vertex ∘ K.src) E.src
  tgt := Sum.elim (m.vertex ∘ K.tgt) E.tgt
  left
    | .inl f => m.path (K.left f)
    | .inr f => E.left f
  right
    | .inl f => m.path (K.right f)
    | .inr f => E.right f

/-- Identify the two typed endpoints after substitution of a context. -/
theorem context (p : Path x y) (q : Path y z) {u : V} (l : Path z u) :
    m.path ((p.comp q).comp l) = ((m.path p).comp (m.path q)).comp (m.path l) := by
  rw [path_comp, path_comp]

/-- Change only the parallel path indices of a rewrite. -/
def reindex {D : Faces W} {x y : W} {a b c d : Path x y}
    (h : a = c) (h' : b = d) (e : Step D c d) : Step D a b :=
  h.symm ▸ h'.symm ▸ e

/-- Every old rewrite keeps its face, orientation and both contexts. -/
def step : Step K.toFaces a b → Step (m.faces K E) (m.path a) (m.path b)
  | .positive f p q => reindex (D := m.faces K E)
      (m.context p _ q) (m.context p _ q)
      (Step.positive (D := m.faces K E) (Sum.inl f) (m.path p) (m.path q))
  | .negative f p q => reindex (D := m.faces K E)
      (m.context p _ q) (m.context p _ q)
      (Step.negative (D := m.faces K E) (Sum.inl f) (m.path p) (m.path q))

/-- The positive orientation keeps the name and uses both mapped contexts. -/
theorem step_positive (f : K.F) (p : Path x (K.src f)) (q : Path (K.tgt f) y) :
    m.step K E (Step.positive (D := K.toFaces) f p q) =
      reindex (m.context p (K.left f) q) (m.context p (K.right f) q)
        (Step.positive (D := m.faces K E) (Sum.inl f) (m.path p) (m.path q)) := rfl

/-- A reverse rewrite has the same contexts and the opposite endpoints. -/
theorem step_negative (f : K.F) (p : Path x (K.src f)) (q : Path (K.tgt f) y) :
    m.step K E (Step.negative (D := K.toFaces) f p q) =
      reindex (m.context p (K.right f) q) (m.context p (K.left f) q)
        (Step.negative (D := m.faces K E) (Sum.inl f) (m.path p) (m.path q)) := rfl

end Substitute
end SHIGURE.Ariadne
