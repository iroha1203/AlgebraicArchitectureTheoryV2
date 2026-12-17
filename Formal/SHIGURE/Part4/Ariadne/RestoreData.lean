import Formal.SHIGURE.Part4.Ariadne.DemandCriterion
import Formal.SHIGURE.Part4.Ariadne.BlocksFinite

/-! # Prescribing every candidate value in Theorem 11.8

## Implementation notes

Use a full tuple with zero outside the permission set. This retains
the same candidate names when the permission set changes. The
remaining equation is in the original relative face space.
-/

noncomputable section
namespace SHIGURE.Ariadne.Restore
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space Demand
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
variable {H : Frame K R} (e : L.P.Fixed H) [Fintype L.Candidate]
  (y : ∀ d : L.Candidate, R.A d.val.2.1)

/-- The residual demand on the always allowed edges of Theorem 11.8. -/
def residual : G2 k L.P R :=
  let rhs : G2 k L.P R := -L.P.defect H e
  rhs - ∑ d, contribution k L R lin d (y d)

/-- The quotient equation is precisely the condition that the
residual can be lifted through D. -/
theorem residual_iff :
    residual k L R lin e y ∈ LinearMap.range (D k L R lin) ↔
      ∑ d, B k L R lin d (y d) = demand k L R lin e := by
  conv_lhs => rw [← ker_project, LinearMap.mem_ker]
  unfold residual
  dsimp only
  rw [map_sub, map_sum, sub_eq_zero, eq_comm]
  rfl

/-- Theorem 11.8. Keep all actual operations realizing the prescribed tuple. -/
abbrev WithValues (S : Set L.Candidate) :=
  {A : Repair H L S // ∀ d : L.Candidate, A.coord d.val = y d}

end SHIGURE.Ariadne.Restore
