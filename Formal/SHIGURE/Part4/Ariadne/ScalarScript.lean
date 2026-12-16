import Formal.SHIGURE.Part4.Ariadne.ScalarData

/-! # Linearity of the signed sums in Construction 11.2

## Implementation notes

The linear edge transports of Theorem 11.7 act on the suffix of each
oriented rewrite. Bundling the existing additive differential preserves
its evaluation on each three-cell. A matrix presentation would require
bases, which play no role in this calculation.
-/

noncomputable section
namespace SHIGURE.Ariadne.Scalar
open CategoryTheory Quiver
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {x y : V} (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

include lin in
/-- The suffix transport in `Frame.weight` respects scalars in both
orientations by path linearity from Theorem 11.7's edge hypothesis. -/
theorem weight_smul (r : k) (d : R.C2 K) {a b : Path x y} (e : Step K.toFaces a b) :
    Frame.weight R (K := K) (r • d) e = r • Frame.weight R (K := K) d e := by
  cases e with
  | positive f _ w => exact rho_smul k lin w r (d f)
  | negative f _ w =>
    rw [Frame.weight, Frame.weight, smul_neg]
    exact congrArg Neg.neg (rho_smul k lin w r (d f))

include lin in
/-- Extending `weight_smul` over a script gives the scalar law for the
signed sum `Frame.total` of Construction 11.2. -/
theorem total_smul (r : k) (d : R.C2 K) {a b : Path x y} (c : Script K.toFaces a b) :
    Frame.total R (K := K) (r • d) c = r • Frame.total R (K := K) d c := by
  induction c with
  | nil => exact (smul_zero r).symm
  | cons c e ih =>
    rw [Frame.total, Frame.total, ih, weight_smul k lin, smul_add]

include lin in
/-- The two signed sums defining `Selection.d2` scale together under
the linear transport assumption of Theorem 11.7. -/
theorem d2_smul (r : k) (d : R.C2 K) : R.d2 K (r • d) = r • R.d2 K d := by
  funext g
  simp only [Pi.smul_apply, Selection.d2_apply, Frame.sum_apply, total_smul k lin, smul_sub]

/-- The face differential of Construction 11.2 as a linear map over
the arbitrary field of Theorem 11.7. -/
def face (K : Cells V) : R.C2 K →ₗ[k] R.C3 K :=
  { R.d2 K with map_smul' := d2_smul k lin (K := K) }

/-- Evaluate `face` by the original differential so that the additive
complex identities of Lemma 11.3 apply directly. -/
theorem face_apply (K : Cells V) (d : R.C2 K) : face k lin K d = R.d2 K d := rfl

end SHIGURE.Ariadne.Scalar
