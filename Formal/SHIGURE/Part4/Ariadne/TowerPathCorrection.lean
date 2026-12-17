import Formal.SHIGURE.Part4.Ariadne.TowerPathData

/-! # Path corrections and the first two cochain squares in Construction 11.20 -/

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
  {T : Triple p q p' q' X Y}

/-- Construction 11.20. The primitive comparison preserves the transported
sum in (11.3) by naturality along the last edge of each path. -/
theorem Preserves.correction (h : Preserves T H H') (c : R.C1) (a : Path x y) :
    phi T R R' y (R.T c a) = R'.T (map1 T R R' c) a := by
  induction a with
  | nil => rw [R.T_nil, R'.T_nil, map_zero]
  | @cons y z a e ih =>
    change phi T R R' z (R.T c (a.comp e.toPath)) =
      R'.T (map1 T R R' c) (a.comp e.toPath)
    rewrite [R.T_comp, R'.T_comp, R.T_edge, R'.T_edge, map_add, h.rho, ih]
    rfl

/-- Construction 11.20. Applying the primitive comparison to the vertex
difference in (11.3) gives the difference of the compared vertices. -/
theorem Preserves.d0 (h : Preserves T H H') (b : R.C0) :
    map1 T R R' (R.d0 b) = R'.d0 (map0 T R R' b) := by
  funext e
  change phi T R R' e.2.1 (R.d0 b e) = R'.d0 (map0 T R R' b) e
  rw [R.d0_edge, R'.d0_edge, map_sub]
  exact congrArg (fun t => phi T R R' e.2.1 (b e.2.1) - t) (h.rho e.2.2.toPath (b e.1))

/-- Construction 11.20. The primitive comparison preserves the face
differential of (11.3) by comparing the two path sums separately. -/
theorem Preserves.d1 (h : Preserves T H H') (c : R.C1) :
    map2 T R R' K (R.d1 K c) = R'.d1 K (map1 T R R' c) := by
  funext f
  change phi T R R' (K.tgt f) (R.d1 K c f) = R'.d1 K (map1 T R R' c) f
  rw [R.d1_face, R'.d1_face, map_sub, h.correction, h.correction]

end SHIGURE.Ariadne.TowerMap
