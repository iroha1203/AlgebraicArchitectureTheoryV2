import Formal.SHIGURE.Part4.DeformationsObstructions.BandRatio
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverVertex

/-! # Transition arrows defined over full ordered double intersections -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

/-- A transition for every ordered pair, without a cocycle condition. -/
def Transitions (D : Diagram.{u,v,t,r,z} U) :=
  ∀ s : Simplex I 1, D.obj (here (s 1) (overlap_le U s 1)) ⟶
    D.obj (here (s 0) (overlap_le U s 0))

/-- Conjugation is required only of the given arrows. -/
def Aligned (L : Band D M) (g : Transitions D) := ∀ s, L.Central (g s)

/-- Include any common region into the full ordered intersection. -/
theorem pair_le {A : Region U} {i j : I} (hi : A ≤ piece U i) (hj : A ≤ piece U j)
    (e : i < j) : A ≤ overlap U (pair e) := by
  intro x hx k
  rcases (show ∀ t : Fin 2, t = 0 ∨ t = 1 by decide) k with rfl | rfl
  · exact hi hx
  · exact hj hx

namespace Transitions
variable (g : Transitions D) {A : Region U} {i j : I}

/-- Use the actual transition on a smaller common region. -/
def link (hi : A ≤ piece U i) (hj : A ≤ piece U j) (e : i < j) :
    D.obj (here j hj) ⟶ D.obj (here i hi) :=
  D.cut (pair_le hi hj e) (g (pair e))

/-- Taking a link commutes with further restriction. -/
theorem cut_link {B : Region U} (h : B ≤ A) (hi : A ≤ piece U i) (hj : A ≤ piece U j)
    (e : i < j) : D.cut h (g.link hi hj e) = g.link (h.trans hi) (h.trans hj) e :=
  D.cut_cut _ _ _

end Transitions

/-- Transport through an ordered transition also holds on each smaller intersection. -/
theorem Aligned.link {L : Band D M} {g : Transitions D} (hg : Aligned L g)
    {A : Region U} {i j : I} (hi : A ≤ piece U i) (hj : A ≤ piece U j) (e : i < j) :
    L.Central (g.link hi hj e) :=
  Band.Central.cut (hg (pair e)) (pair_le hi hj e)

end SHIGURE.Banded
