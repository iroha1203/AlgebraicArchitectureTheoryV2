import Formal.SHIGURE.Part4.Ariadne.ScopeComplex
import Formal.SHIGURE.Part4.Ariadne.ScopeInclusion

/-! # The cochain maps for scope enlargement in (11.4)

## Implementation notes

Degrees two and three are literally the same groups for both
scopes. The map there is the identity, so the final square is
independent of the chosen inclusion.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}

namespace Layout
variable (L : Layout K) (R : Selection p q X) {S T : Set L.Candidate}

/-- Reidentification preserves the same edge corrections at a larger scope. -/
theorem d0_inc0 (a : S ⊆ T) (b : L.C0 R S) :
    L.d0 R T (L.inc0 R a b) = L.inc1 R a (L.d0 R S b) := rfl

/-- Allowing more candidates preserves every adjusted face value. -/
theorem d1_inc1 (a : S ⊆ T) (h : L.C1 R S) :
    L.d1 R T (L.inc1 R a h) = L.d1 R S h := rfl

/-- If two permitted corrections differ by an ambient vertex differential,
the relative vertex assignment already preserves the forbidden edges. -/
theorem mem_C0_of_difference (b : L.P.rel0 R) (h k : L.C1 R S)
    (e : k.val = h.val + R.d0 b.val) : b.val ∈ L.C0 R S := by
  refine ⟨b.property, ?_⟩
  change R.d0 b.val ∈ L.C1 R S
  have m := (L.C1 R S).sub_mem k.property h.property
  rwa [e, add_sub_cancel_left] at m

end Layout
end SHIGURE.Ariadne
