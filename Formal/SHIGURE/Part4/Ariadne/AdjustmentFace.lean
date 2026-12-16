import Formal.SHIGURE.Part4.Ariadne.AdjustmentVertex
import Formal.SHIGURE.Part4.Ariadne.PastingClosure

/-! # Face differential and the first complex identity in Lemma 11.3 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Selection
variable (R : Selection p q X)

/-- The degree one differential in (11.3). -/
def d1 (K : Cells V) : R.C1 →+ R.C2 K where
  toFun h f := R.correction (K.left f) h - R.correction (K.right f) h
  map_zero' := by funext f; simp
  map_add' h k := by funext f; simp only [Pi.add_apply, map_add, add_sub_add_comm]

/-- Evaluate the differential on a face using the actual two path corrections. -/
theorem d1_face (K : Cells V) (h : R.C1) (f : K.F) :
    R.d1 K h f = R.T h (K.left f) - R.T h (K.right f) := rfl

end Selection

namespace Frame
variable {K : Cells V} {R : Selection p q X} (H : Frame K R)

include H in
/-- The degree zero image consists of cocycles since the two paths
have equal kernel transport and common endpoints. -/
theorem d1_d0 (b : R.C0) : R.d1 K (R.d0 b) = 0 := by
  funext f
  rw [R.d1_face, R.T_d0, R.T_d0, H.rho_face, sub_self, Pi.zero_apply]

include H in
/-- In a context the initial segment cancels and only the final
segment transports the difference of the two path corrections. -/
theorem T_context (h : R.C1) (f : K.F) (l : Path x (K.src f)) (r : Path (K.tgt f) y) :
    R.T h ((l.comp (K.left f)).comp r) - R.T h ((l.comp (K.right f)).comp r) =
      R.rho r (R.d1 K h f) := by
  simp only [R.T_comp, H.rho_face f, add_sub_add_right_eq_sub,
    ← map_sub, add_sub_add_left_eq_sub, R.d1_face]

end Frame
end SHIGURE.Ariadne
