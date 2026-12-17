import Formal.SHIGURE.Part4.Ariadne.TowerPathData

/-! # Naturality of the face differential in Construction 11.20

The comparison of primitive data gives naturality of suffix transport.
Extending it over signed rewrites compares the two scripts of each
three-cell on arbitrary face cochains.
-/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n'
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}
  {T : Triple p q p' q' X Y} {a b : Path x y}

/-- For either orientation in Construction 11.2, the suffix in
`Frame.weight` carries the face value by the transport of Construction 11.20. -/
theorem Preserves.weight (h : Preserves T H H') (c : R.C2 K) (e : Step K.toFaces a b) :
    phi T R R' y (Frame.weight R (K := K) c e) =
      Frame.weight R' (K := K) (map2 T R R' K c) e := by
  cases e with
  | positive f _ w => exact h.rho w (c f)
  | negative f _ w =>
    rw [Frame.weight, Frame.weight, map_neg]
    exact congrArg Neg.neg (h.rho w (c f))

/-- Additivity of the kernel map in Construction 11.20 extends the
comparison of individual steps to the recursive sum `Frame.total`. -/
theorem Preserves.total (h : Preserves T H H') (c : R.C2 K) (l : Script K.toFaces a b) :
    phi T R R' y (Frame.total R (K := K) c l) =
      Frame.total R' (K := K) (map2 T R R' K c) l := by
  induction l with
  | nil => exact map_zero (phi T R R' y)
  | cons _ e ih =>
    rw [Frame.total, Frame.total, map_add, ih, h.weight c e]

/-- Evaluate the comparison of Construction 11.20 on the homomorphism
`Frame.sum` used for each side of a three-cell. -/
theorem Preserves.sum (h : Preserves T H H') (c : R.C2 K) (l : Script K.toFaces a b) :
    phi T R R' y (Frame.sum R l c) = Frame.sum R' l (map2 T R R' K c) :=
  h.total c l

/-- Construction 11.20 in degree two. The two script sums commute
with the comparison of primitive data, hence so does their difference. -/
theorem Preserves.d2 (h : Preserves T H H') (c : R.C2 K) :
    map3 T R R' K (R.d2 K c) = R'.d2 K (map2 T R R' K c) := by
  funext g
  change phi T R R' (K.finish g) (R.d2 K c g) = R'.d2 K (map2 T R R' K c) g
  rw [Selection.d2_apply, Selection.d2_apply, map_sub, h.sum c (K.upper g), h.sum c (K.lower g)]

end SHIGURE.Ariadne.TowerMap
