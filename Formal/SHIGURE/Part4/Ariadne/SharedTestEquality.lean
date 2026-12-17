import Formal.SHIGURE.Part4.Ariadne.SharedTestChecks
import Formal.SHIGURE.Part4.Ariadne.EliminateBasis

/-! # Reduction to scalar equality in Theorem 11.7, step 5 -/

namespace SHIGURE.Ariadne.SharedTest
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (C : J → Chart k L H)
variable [DecidableEq k] (rows : ∀ x, List (R.A x →ₗ[k] k))
  (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b)

include sep in
/-- The available coordinate rows in step 5 suffice to test equality
in each vertical kernel without enumerating its elements. -/
theorem same (x : V) (a b : R.A x) :
    (rows x).all (fun r => decide (r a = r b)) = true ↔ a = b := by
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨sep x _ _, fun e r _ => congrArg r e⟩

include sep in
/-- The forbidden zero test in step 2 uses the same finite coordinates
as equality of two public values. -/
theorem null_iff (x : V) (a : R.A x) :
    (rows x).all (fun r => decide (r a = 0)) = true ↔ a = 0 := by
  simpa only [map_zero] using same rows sep x a 0

omit [DecidableEq k] in
/-- Theorem 11.7, step 5. The supplied bases provide separating rows
simultaneously for all vertices and for both kinds of overlap. -/
theorem basis_rows {n : V → ℕ} (b : ∀ x, Module.Basis (Fin (n x)) k (R.A x))
    (x : V) (a c : R.A x) (h : ∀ f ∈ List.ofFn (b x).coord, f a = f c) : a = c :=
  Eliminate.separates (k := k) (Y := R.A x) (b x) a c h

end SHIGURE.Ariadne.SharedTest
