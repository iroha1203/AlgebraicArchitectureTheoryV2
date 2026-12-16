import Formal.SHIGURE.Part4.Ariadne.ScalarData

/-! # Linear path corrections and differentials for Theorem 11.7

## Implementation notes

Extend the additive maps of (11.3) on the projection kernels of Setting 11.1.
This retains the named edge and face coordinates used by restriction to closed
parts. A matrix presentation would require bases before making these restrictions.
Only linearity of edge transport from Theorem 11.7 is needed for the scalar laws.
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

include lin in
/-- For (11.3), linear edge transport lets a scalar pass through each path correction. -/
theorem T_smul (a : Path x y) (r : k) (h : R.C1) :
    R.T (r • h) a = r • R.T h a := by
  induction a with
  | nil => rw [R.T_nil, R.T_nil, smul_zero]
  | cons a e ih =>
    change R.T (r • h) (a.comp e.toPath) = r • R.T h (a.comp e.toPath)
    rw [R.T_comp, R.T_comp, R.T_edge, R.T_edge, ih, rho_smul k lin,
      Pi.smul_apply, smul_add]

include lin in
/-- The endpoint difference in (11.3) respects scalars by linearity on the named edge. -/
theorem d0_smul (r : k) (b : R.C0) : R.d0 (r • b) = r • R.d0 b := by
  funext e
  simp only [R.d0_edge, Pi.smul_apply, lin, smul_sub]

/-- Linear reidentification map for Theorem 11.7, using the edge law via `d0_smul`. -/
def vertex : R.C0 →ₗ[k] R.C1 :=
  { R.d0 with map_smul' := d0_smul k lin }

/-- Evaluate `vertex` with the original degree zero differential of (11.3). -/
theorem vertex_apply (b : R.C0) : vertex k lin b = R.d0 b := rfl

include lin in
/-- Both paths in the face difference (11.3) use the same scalar law `T_smul`. -/
theorem d1_smul (K : Cells V) (r : k) (h : R.C1) :
    R.d1 K (r • h) = r • R.d1 K h := by
  funext f
  simp only [R.d1_face, Pi.smul_apply, T_smul k lin, smul_sub]

/-- Linear face differential for Theorem 11.7, using linear edge transport via `d1_smul`. -/
def differential (K : Cells V) : R.C1 →ₗ[k] R.C2 K :=
  { R.d1 K with map_smul' := d1_smul k lin K }

/-- Evaluate `differential` with the original degree one differential of (11.3). -/
theorem differential_apply (K : Cells V) (h : R.C1) :
    differential k lin K h = R.d1 K h := rfl

end SHIGURE.Ariadne.Scalar
