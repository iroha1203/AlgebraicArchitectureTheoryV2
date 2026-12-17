import Formal.SHIGURE.Part4.DeformationsObstructions.ChartChange

/-! # Changes of coefficients along affine paths in Section 12.4

The comparison uses additivity at the vertices and compatibility with the
fixed linear parts on edges. In particular it applies to substitutions
of coefficients constructed by `Change.ofLinear` before imposing the Law.
-/

namespace SHIGURE.AffineReduction
open Ariadne Quiver
universe u v w t a b r s
variable {k : Type u} [CommRing k] {T : Type a} [CommRing T]
  {V : Type w} [Quiver.{t} V]
namespace Core
variable {P : Core.{u,v,w,t} k V} {Q : Core.{a,b,w,t} T V}
  {x y : V} (F : Change P Q) (K : Cells.{w,t,r,s} V)
namespace Change

/-- For the path translations of Section 12.4, edge compatibility of
`Change` extends to the transported sum along any path. -/
theorem accumulate (h : P.Values) (p : Path x y) :
    F.atVertex y (P.accumulate h p) = Q.accumulate (F.edges h) p := by
  induction p with
  | nil => exact map_zero (F.atVertex x)
  | @cons y z p e ih =>
    change F.atVertex z (P.ρ ⟨y,z,e⟩ (P.accumulate h p) + h ⟨y,z,e⟩) =
      Q.ρ ⟨y,z,e⟩ (Q.accumulate (F.edges h) p) + F.atVertex z (h ⟨y,z,e⟩)
    rw [map_add, F.natural ⟨y,z,e⟩, ih]

/-- In the comparison equation of Section 12.4, `Change.natural` transports
the vertex correction at the source before taking the endpoint difference. -/
theorem d0 (b : P.C0) (e : Edge V) :
    F.atVertex e.2.1 (P.d0 b e) = Q.d0 (fun x => F.atVertex x (b x)) e := by
  change F.atVertex e.2.1 (b e.2.1 - P.ρ e (b e.1)) =
    F.atVertex e.2.1 (b e.2.1) - Q.ρ e (F.atVertex e.1 (b e.1))
  rw [map_sub, F.natural]

/-- For the Law correction of Section 12.4, `Change.accumulate` applies to
both paths of each face with the same map at their common target. -/
theorem d1 (h : P.Values) (i : K.F) :
    F.atVertex (K.tgt i) (P.d1 K h i) = Q.d1 K (F.edges h) i := by
  change F.atVertex (K.tgt i) (P.accumulate h (K.left i) - P.accumulate h (K.right i)) =
    Q.accumulate (F.edges h) (K.left i) - Q.accumulate (F.edges h) (K.right i)
  rw [map_sub, F.accumulate, F.accumulate]

end Change
end Core

end SHIGURE.AffineReduction
