import Formal.SHIGURE.Part4.Ariadne.PieceComplex
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Equiv.Basic

/-! # Linear transport for Theorem 11.7

## Implementation notes

Put the module structures directly on the additive projection kernels
from Setting 11.1. Only commutation with scalar multiplication on named
edges is additional input. Composition and bijectivity come from the
same strong lifts and frame as in the abelian construction.
-/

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

/-- The original edge transport as a linear map. -/
def edge (e : Edge V) : R.A e.1 →ₗ[k] R.A e.2.1 :=
  { R.edgeRho e with map_smul' := lin e }

include lin in
/-- Scalar multiplication commutes with the actual transport along every path. -/
theorem rho_smul (a : Path x y) (r : k) (b : R.A x) :
    R.rho a (r • b) = r • R.rho a b := by
  induction a with
  | nil => rw [R.rho_nil, R.rho_nil]
  | @cons y z a e ih =>
    change R.rho (a.comp e.toPath) _ = _ • R.rho (a.comp e.toPath) _
    rw [R.rho_comp, R.rho_comp, ih]
    exact lin ⟨y, z, e⟩ r _

/-- The linear isomorphism along a path, with inverse supplied by Setting 11.1. -/
def transport (H : Frame K R) (a : Path x y) : R.A x ≃ₗ[k] R.A y :=
  { H.rhoEquiv a with map_smul' := rho_smul k lin a }

/-- The derived linear equivalence acts by the original homomorphism. -/
theorem transport_apply (H : Frame K R) (a : Path x y) (b : R.A x) :
    transport k lin H a b = R.rho a b := rfl

end SHIGURE.Ariadne.Scalar
