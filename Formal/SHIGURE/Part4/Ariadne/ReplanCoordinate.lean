import Formal.SHIGURE.Part4.Ariadne.ReplanDivide
import Formal.SHIGURE.Part4.Ariadne.ReplanExtend
import Formal.SHIGURE.Part4.Ariadne.CollectSupports
import Formal.SHIGURE.Part4.Ariadne.EffectiveRaw
import Formal.SHIGURE.Part4.Ariadne.EffectiveArrows

/-! # Computing new local coordinates from recovered edge values -/

namespace SHIGURE.Ariadne.Replan
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (T : Chart k L H)
open Blocks Partition
variable [DecidablePred (· ∈ L.always)] [DecidablePred (· ∈ L.candidates)]
  [DecidablePred (· ∈ T.O)] (zero : ∀ x, R.A x) (hz : ∀ x, zero x = 0)
  (M : Space.C2 k L.P T.U R →ₗ[k] Private k L T.O T.U R)
  (ext : ∀ y : LinearMap.range (actual k T.lin L T.O T.U H T.fixed).D, M y.val = T.lift.lift y)

omit [DecidablePred (· ∈ L.always)] [DecidablePred (· ∈ L.candidates)]
    [DecidablePred (· ∈ T.O)] in
include ext in
/-- Step 5. Any computed extension of the chosen section agrees with
the local inverse on admissible inputs, even after replacing the lift. -/
theorem decode_eq (a : T.Obj) :
    let A := actual k T.lin L T.O T.U H T.fixed
    Effective.decode A M (Effective.pair A a.point) =
      (Fiber.recov A T.lift a.point).val := by
  intro A
  exact Prod.ext (congrArg (· + a.point.2.val) (ext (Fiber.residual A a.point.1))) rfl

include ext in
/-- Theorem 11.7, step 5. Compute the two new supports and apply
(11.9). The resulting coordinates are the target point whenever the
input values are its recovered correction. The extension condition
is supplied by computed for any effective choice of section. -/
theorem coordinate (a : T.Obj) (v : Space.C1 k L.P T.U R)
    (hv : ∀ d, v.val d = (T.get.obj a).solve.h.val d) :
    let A := actual k T.lin L T.O T.U H T.fixed
    Effective.encode A M (divide T.U T.O zero hz v) = Effective.pair A a.point := by
  have h : v = Space.correction k (T.get.obj a) := Subtype.ext (funext hv)
  rw [h, divide_eq, ← Collect.supports, ← decode_eq T M ext]
  exact Effective.encode_decode _ _ _

end SHIGURE.Ariadne.Replan
