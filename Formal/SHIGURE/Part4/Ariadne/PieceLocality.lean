import Formal.SHIGURE.Part4.Ariadne.PieceData

/-! # Locality of the three differentials in Construction 11.2

## Implementation notes

Check independence before restricting each differential. For the
first differential use both endpoints of each edge. For the remaining
ones use induction on paths and on the actual rewrite sequences.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Closed
open Piece
variable {K : Cells V} (U : Closed K) (R : Selection p q X)

/-- The vertex differential commutes with restriction by endpoint closure. -/
theorem d0_cut (b : R.C0) : U.d0 R (U.cut0 R b) = U.cut1 R (R.d0 b) := by
  refine localMap_cut R.d0 ?_ b
  intro a a' h
  apply cut_eq.mpr
  intro e he
  obtain ⟨s, t⟩ := U.edge e he
  rw [R.d0_edge, R.d0_edge, cut_eq.mp h _ t, cut_eq.mp h _ s]

/-- Only the retained coordinates affect the correction of a retained path. -/
theorem T_local {h k : R.C1} (e : U.cut1 R h = U.cut1 R k)
    (a : Path x y) (ha : Along U.edges a) : R.T h a = R.T k a := by
  induction a with
  | nil => rfl
  | cons a l ih => rw [Selection.T, Selection.T, ih ha.1, cut_eq.mp e _ ha.2]

/-- The edge differential uses only the two retained paths of each face. -/
theorem d1_cut (h : R.C1) : U.d1 R (U.cut1 R h) = U.cut2 R (R.d1 K h) := by
  refine localMap_cut (R.d1 K) ?_ h
  intro a b e
  apply cut_eq.mpr
  intro f hf
  obtain ⟨_, _, l, r⟩ := U.face f hf
  rw [R.d1_face, R.d1_face, U.T_local R e _ l, U.T_local R e _ r]

/-- A retained rewrite uses the same signed value in the two cochains. -/
theorem weight_local {c d : R.C2 K} (e : U.cut2 R c = U.cut2 R d)
    {a b : Path x y} (l : Step K.toFaces a b) (hl : l.inside U.edges U.faces) :
    Frame.weight R (K := K) c l = Frame.weight R (K := K) d l := by
  cases l <;> rw [Frame.weight, Frame.weight, cut_eq.mp e _ hl.1]

/-- The entire sum is insensitive to changes at discarded faces. -/
theorem total_local {c d : R.C2 K} (e : U.cut2 R c = U.cut2 R d)
    {a b : Path x y} (l : Script K.toFaces a b) (hl : During U.edges U.faces l) :
    Frame.total R (K := K) c l = Frame.total R (K := K) d l := by
  induction l with
  | nil => rfl
  | cons l m ih =>
    rw [Frame.total, Frame.total, ih hl.1, U.weight_local R e m hl.2]

/-- The last differential commutes with restriction by script closure. -/
theorem d2_cut (d : R.C2 K) : U.d2 R (U.cut2 R d) = U.cut3 R (R.d2 K d) := by
  refine localMap_cut (R.d2 K) ?_ d
  intro c c' e
  apply cut_eq.mpr
  intro g hg
  obtain ⟨_, _, _, _, l, r⟩ := U.triple g hg
  simp only [Selection.d2_apply, Frame.sum_apply]
  rw [U.total_local R e _ l, U.total_local R e _ r]

end Closed
end SHIGURE.Ariadne
