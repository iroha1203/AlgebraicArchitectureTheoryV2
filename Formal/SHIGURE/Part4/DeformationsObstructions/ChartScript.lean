import Formal.SHIGURE.Part4.DeformationsObstructions.ChartChange

/-! # Changes of coefficients along comparison scripts in Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open Ariadne Quiver
universe u v w t a b r s
variable {k : Type u} [CommRing k] {T : Type a} [CommRing T]
  {V : Type w} [Quiver.{t} V]
namespace Core
variable {P : Core.{u,v,w,t} k V} {Q : Core.{a,b,w,t} T V}
  {x y : V} (F : Change P Q) (K : Cells.{w,t,r,s} V)
namespace Change
variable {p q : Path x y}

/-- For each step of Construction 11.2, edge naturality transports the face
along the suffix and additivity accounts for the reverse orientation. -/
theorem weight (e : Step K.toFaces p q) (c : P.C2 K) :
    F.atVertex y (P.weight K e c) = Q.weight K e (F.faces K c) := by
  cases e with
  | positive i l r => exact F.carry r (c i)
  | negative i l r =>
    change F.atVertex y (-(P.carry r (c i))) = -(Q.carry r (F.atVertex _ (c i)))
    rw [map_neg, F.carry]

/-- Additivity extends the single-step comparison to the signed sum
over any script of Construction 11.2. -/
theorem replay (l : Script K.toFaces p q) (c : P.C2 K) :
    F.atVertex y (P.replay K l c) = Q.replay K l (F.faces K c) := by
  induction l with
  | nil => exact map_zero (F.atVertex y)
  | cons l e ih =>
    change F.atVertex y (P.weight K e c + P.replay K l c) =
      Q.weight K e (F.faces K c) + Q.replay K l (F.faces K c)
    rw [map_add, F.weight, ih]

/-- For the affine comparison of Section 12.4, a change intertwining the
edge maps preserves the difference of the two scripts of each 3-cell. -/
theorem d2 (c : P.C2 K) (i : K.G) :
    F.atVertex (K.finish i) (P.d2 K c i) = Q.d2 K (F.faces K c) i := by
  change F.atVertex (K.finish i) (P.replay K (K.upper i) c - P.replay K (K.lower i) c) =
    Q.replay K (K.upper i) (F.faces K c) - Q.replay K (K.lower i) (F.faces K c)
  rw [map_sub, F.replay, F.replay]

end Change
end Core

end SHIGURE.AffineReduction
