import Formal.SHIGURE.Part4.Ariadne.RestoreExtract

/-! # Actual repairs over a prescribed candidate tuple -/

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
  (S : Set L.Candidate) (hy : ∀ d : L.Candidate, d ∉ S → y d = 0)

/-- The preimage of the residual on always allowed edges. -/
abbrev FiberAt :=
  {x : scope k L R ∅ // D k L R lin x = residual k L R lin e y}

/-- Theorem 11.8. Return the actual operations and lifts for one
solution of the residual equation with the prescribed support. -/
def realize (hy : ∀ d : L.Candidate, d ∉ S → y d = 0) (a : FiberAt k L R lin e y) :
    WithValues L R (H := H) y S := by
  let u := solution k L R lin e y S a.val hy a.property
  refine ⟨u.realize, fun d => ?_⟩
  have h : u.realize.coord = u.h.val :=
    congrArg (fun t : Solution H L S => t.h.val) u.solve_realize
  rw [h]
  exact value k L R y a.val d

/-- The resulting repair has exactly the combined edge array. -/
theorem realized (hy : ∀ d : L.Candidate, d ∉ S → y d = 0) (a : FiberAt k L R lin e y) :
    (realize k L R lin e y S hy a).val.coord = (combine k L R y a.val).val :=
  congrArg (fun t : Solution H L S => t.h.val)
    (solution k L R lin e y S a.val hy a.property).solve_realize

end SHIGURE.Ariadne.Restore
