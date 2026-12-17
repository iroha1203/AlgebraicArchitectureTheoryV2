import Formal.SHIGURE.Part4.Ariadne.RestoreAssemble

/-! # Reading the remaining unknowns from actual operations -/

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
  (S : Set L.Candidate) (a : WithValues L R (H := H) y S)

/-- The original correction as a relative cochain. -/
def cochain : G1 k L.P R := ⟨a.val.coord, a.val.admissible.1⟩

/-- The always allowed part of a repair having the prescribed values. -/
def extract : scope k L R ∅ := rest k L R (cochain k L R y S a)

/-- Theorem 11.8. Every repair gives a solution of the residual equation. -/
theorem extracted :
    D k L R lin (extract k L R y S a) = residual k L R lin e y := by
  refine eq_sub_iff_add_eq.mpr ?_
  have hd : globalD1 k lin L.P (cochain k L R y S a) = -L.P.defect H e :=
    Subtype.ext a.val.solve.equation
  rw [equation] at hd
  have hy : (fun d : L.Candidate => (cochain k L R y S a).val d.val) = y := funext a.property
  have hs := congrArg (fun z : ∀ d : L.Candidate, R.A d.val.2.1 =>
    ∑ d, contribution k L R lin d (z d)) hy
  dsimp only at hs
  rw [← hs]
  exact hd

/-- Theorem 11.8. Every realization passes the quotient equation. -/
theorem necessary (a : WithValues L R (H := H) y S) :
    ∑ d, B k L R lin d (y d) = demand k L R lin e :=
  (residual_iff k L R lin e y).mp ⟨_, extracted k L R lin e y S a⟩

end SHIGURE.Ariadne.Restore
