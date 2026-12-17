import Formal.SHIGURE.Part4.Ariadne.SharedTestEquality

/-! # Finite comparison of all vertex labels in (11.8) -/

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
variable [Fintype (Vertices C)] {S : Set L.Candidate} {a b : Glue C S}
include sep

/-- Theorem 11.7, step 5. For a family of local arrows the finite test
compares precisely the labels required by Match, including at vertices
that do not occur on an edge. -/
theorem vertices_iff (f : ∀ i, a.point i ⟶ b.point i) :
    vertices C rows (fun i => Fiber.label (f i)) = true ↔ Match (a := a) (b := b) f := by
  rw [vertices, decide_eq_true_eq]
  constructor
  · intro h i j x hi hj
    exact (same rows sep x _ _).mp (h ⟨i, j, x, hi, hj⟩)
  · rintro h ⟨i, j, x, hi, hj⟩
    exact (same rows sep x _ _).mpr (h i j x hi hj)

/-- Step 5 of Theorem 11.7. A successful check is necessary and
sufficient to recover an actual strict comparison with the given parts. -/
theorem arrow_iff (f : ∀ i, a.point i ⟶ b.point i) :
    vertices C rows (fun i => Fiber.label (f i)) = true ↔
      ∃ g : Assembly.Arrow a b, g.part = f := by
  rw [vertices_iff C rows sep (a := a) (b := b)]
  exact ⟨fun h => ⟨⟨f, h⟩, rfl⟩, fun ⟨g, e⟩ => e ▸ g.agree⟩

end SHIGURE.Ariadne.SharedTest
