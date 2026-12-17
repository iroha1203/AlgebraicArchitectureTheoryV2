import Formal.SHIGURE.Part4.Ariadne.AssemblyGroupoid
import Formal.SHIGURE.Part4.Ariadne.SharedTestArrows
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets

/-! # Strict enumeration of comparisons in Theorem 11.7 -/

namespace SHIGURE.Ariadne.StrictList
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (C : J → Chart k L H)
open SharedTest
variable [DecidableEq k] [Fintype J] [DecidableEq J]
  (rows : ∀ x, List (R.A x →ₗ[k] k))
  (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b)
variable [Fintype (Vertices C)] {S : Set L.Candidate}
  (a b : Glue C S) [∀ i, Fintype (a.point i ⟶ b.point i)]

/-- Step 5. Start with all local choices of arrows of (11.10) and
compare their actual labels on shared vertices. -/
def comparisons : Finset (∀ i, a.point i ⟶ b.point i) :=
  Finset.univ.filter fun f => vertices C rows (fun i => Fiber.label (f i)) = true

include sep in
/-- Step 5. The separating rows ensure that no incompatible family
of labels is retained, including on isolated vertices. -/
theorem mem_comparisons (f : ∀ i, a.point i ⟶ b.point i) :
    f ∈ comparisons C rows a b ↔ Match (a := a) (b := b) f := by
  simp only [comparisons, Finset.mem_filter, Finset.mem_univ, true_and]
  exact vertices_iff C rows sep (a := a) (b := b) f

/-- Step 5. Each retained family gives one strict arrow with its
original labels. The vertex bases supply the separating rows. -/
def arrowEquiv (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b) :
    ↥(comparisons C rows a b) ≃ (a ⟶ b) where
  toFun f := ⟨f.val, (mem_comparisons C rows sep a b f.val).mp f.property⟩
  invFun g := ⟨g.part, (mem_comparisons C rows sep a b g.part).mpr g.agree⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SHIGURE.Ariadne.StrictList
