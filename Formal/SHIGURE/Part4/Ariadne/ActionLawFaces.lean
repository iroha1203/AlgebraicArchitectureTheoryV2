import Formal.SHIGURE.Part4.Ariadne.ActionLawData

/-! # Face Laws on regular carriers in Proposition 11.5a

On a path, the input is transported by the reference operations while
the successive translations contribute the correction of (11.3).
Agreement of the two transports lets us cancel the input on each face.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y : V}
  {K : Cells V} {R : Selection p q X}

namespace ActionData

/-- Evaluation of the affine operations in Proposition 11.5a on any path,
before imposing the face Laws or restricting the support of the cochain. -/
theorem run_affine (R : Selection p q X) (h : R.C1) (w : Path x y) (b : R.A x) :
    ActiveOps.run (affine R h) w b = R.rho w b + R.T h w := by
  induction w with
  | nil => rw [ActiveOps.run, R.rho_nil, R.T_nil, add_zero]
  | @cons y z w e ih =>
    have he := R.rho_comp w e.toPath b
    change R.rho (w.cons e) b = R.edgeRho ⟨y, z, e⟩ (R.rho w b) at he
    rw [ActiveOps.run, ih, affine, he, Selection.T, map_add, add_assoc]

/-- For a face of the frame in Setting 11.1, the test at each input
reduces to the same signed component of the equation in Theorem 11.5. -/
theorem affine_face_iff (H : Frame K R) (h : R.C1) (f : K.F) (b : R.A (K.src f)) :
    H.delta f + ActiveOps.run (affine R h) (K.left f) b =
      ActiveOps.run (affine R h) (K.right f) b ↔
    R.d1 K h f = -H.delta f := by
  rw [run_affine, run_affine, H.rho_face, add_left_comm (H.delta f), add_right_inj,
    R.d1_face, sub_eq_iff_eq_add, eq_neg_add_iff_add_eq]

/-- The regular action in Proposition 11.5a provides zero as a test input
at every vertex. The resulting equation recovers the Law at all inputs. -/
theorem affine_laws_iff (H : Frame K R) (h : R.C1) :
    (regular (R := R) (affine R h)).Laws H ↔ R.d1 K h = -H.delta := by
  constructor
  · intro hl
    funext f
    exact (affine_face_iff H h f 0).mp (hl f (0 : R.A (K.src f)))
  · intro hd f b
    exact (affine_face_iff H h f b).mpr (congrFun hd f)

/-- For all equivariant operations of Proposition 11.5a, reading the
origins turns exactly the primitive face Laws into the repair equation. -/
theorem laws_iff (H : Frame K R) (op : ActiveOps R.A)
    (he : (regular (R := R) op).Equivariant) :
    (regular (R := R) op).Laws H ↔ R.d1 K (read R op) = -H.delta := by
  have h := affine_laws_iff H (read R op)
  rw [affine_read R op he] at h
  exact h

end ActionData
end SHIGURE.Ariadne
