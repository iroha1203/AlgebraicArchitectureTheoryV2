import Formal.SHIGURE.Part4.Ariadne.RestoreRealize

/-! # Recovering every repair at the specified candidate values -/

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

/-- Subtracting the prescribed tuple from any realizing repair
recovers its always allowed part on the original edge space. -/
theorem extract_val (a : WithValues L R (H := H) y S) :
    (extract k L R y S a).val = cochain k L R y S a - insertAll k L R y := by
  have hy : (fun d : L.Candidate => (cochain k L R y S a).val d.val) = y := funext a.property
  exact congrArg (fun z => cochain k L R y S a - insertAll k L R z) hy

/-- Theorem 11.8. The residual fiber describes exactly the original
operations and lifts with those candidate labels, including empty fibers. -/
def equivalence (hy : ∀ d : L.Candidate, d ∉ S → y d = 0) :
    FiberAt k L R lin e y ≃ WithValues L R (H := H) y S where
  toFun := realize k L R lin e y S hy
  invFun a := ⟨extract k L R y S a, extracted k L R lin e y S a⟩
  left_inv a := by
    refine Subtype.ext (Subtype.ext ?_)
    have h : cochain k L R y S (realize k L R lin e y S hy a) =
        combine k L R y a.val := Subtype.ext (realized k L R lin e y S hy a)
    dsimp only
    rw [extract_val, h, combine, add_sub_cancel_right]
  right_inv a := by
    apply Subtype.ext
    apply Repair.ext
    rw [← Repair.adjusted_coord, ← a.val.adjusted_coord, realized]
    dsimp only
    rw [combine, extract_val, sub_add_cancel]
    rfl

end SHIGURE.Ariadne.Restore
