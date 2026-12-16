import Formal.SHIGURE.Part4.Ariadne.ScalarPiece
import Formal.SHIGURE.Part4.Ariadne.ScalarPath
import Formal.SHIGURE.Part4.Ariadne.ScalarScript

/-! # Differentials on closed pieces as linear maps for Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Scalar
open CategoryTheory Quiver
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R}
  {x y z : V} (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)
variable (U : Closed K)

/-- The linear action on retained edge corrections before the fixed constraint. -/
def localVertex : U.C0 R →ₗ[k] U.C1 R :=
  localize k (vertex k lin) U.vertices U.edges

/-- Use the very same vertex differential as for the abelian comparison. -/
theorem localVertex_apply (b : U.C0 R) : localVertex k lin U b = U.d0 R b := rfl

/-- The linear part of the face equations on the piece. -/
def localEdge : U.C1 R →ₗ[k] U.C2 R :=
  localize k (differential k lin K) U.edges U.faces

/-- Evaluation gives the differential in the original local equation. -/
theorem localEdge_apply (h : U.C1 R) : localEdge k lin U h = U.d1 R h := rfl

/-- The linear three-cell constraints at the next degree. -/
def localFace : U.C2 R →ₗ[k] U.C3 R :=
  localize k (face k lin K) U.faces U.triples

/-- These constraints use precisely the retained scripts and transports. -/
theorem localFace_apply (d : U.C2 R) : localFace k lin U d = U.d2 R d := rfl

end SHIGURE.Ariadne.Scalar
