import Formal.SHIGURE.Part4.Ariadne.RestoreInverse
import Formal.SHIGURE.Part4.Ariadne.RestoreStrict

/-! # Comparing the projected equations of Theorems 11.7 and 11.8 -/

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

include hy in
/-- Theorem 11.8. The projected equation is sufficient for a repair
with the specified supported tuple, and is forced by any such repair. -/
theorem realizable :
    Nonempty (WithValues L R (H := H) y S) ↔
      ∑ d, B k L R lin d (y d) = demand k L R lin e := by
  rw [← (equivalence k L R lin e y S hy).nonempty_congr, ← residual_iff]
  exact nonempty_subtype

include hy in
/-- Theorem 11.8. Eliminating the remaining variables after strict
composition gives exactly the same set of supported candidate tuples. -/
theorem projection {J : Type l} (C : J → Assembly.Chart k L H)
    (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
    (cover : Closed.Covers (fun i => (C i).U)) :
    (∃ a : Assembly.Glue C S, ∀ (i : J) (d : L.Candidate) (hd : d.val ∈ (C i).U.edges),
        (C i).value (a.point i) ⟨d.val, hd⟩ = y d) ↔
      ∑ d, B k L R lin d (y d) = demand k L R lin e :=
  (strict_iff k L R y S C outside cover).symm.trans (realizable k L R lin e y S hy)

end SHIGURE.Ariadne.Restore
