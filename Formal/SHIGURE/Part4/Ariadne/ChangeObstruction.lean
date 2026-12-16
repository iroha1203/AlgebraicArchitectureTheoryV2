import Formal.SHIGURE.Part4.Ariadne.ChangePasting
import Formal.SHIGURE.Part4.Ariadne.ChangeDifferential
import Formal.SHIGURE.Part4.Ariadne.ClassifyGroups

/-! # Restoration of the specified obstruction in Theorem 11.5

## Implementation notes

When the shift moves the fixed part, the new defect need not define
a relative cochain. Subtract the change of origin before restricting.
For a relative shift, the new defect itself is a relative cocycle.
It has the same class in the full relative complex, and in the
scoped complex when the shift also respects the forbidden edges.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace Layout
variable (L : Layout K) (H : Frame K R) (S : Set L.Candidate)
  (e : L.P.Fixed H) (c : H.Coherent)

/-- Translate the new defect back to the old physical origin. -/
def recentered (a : R.C1) : R.C2 K :=
  (show R.C2 K from (H.rebase a).delta) - R.d1 K a

/-- Subtracting the change in the reference defect gives exactly (11.2). -/
theorem recentered_eq (a : R.C1) : recentered H a = H.delta := by
  change (show R.C2 K from (H.rebase a).delta) - R.d1 K a = _
  rw [H.rebase_delta, add_sub_cancel_right]

/-- The translated defect lives in the relative cocycles for every shift. -/
def anchoredCycle (a : R.C1) : L.Z2 R :=
  ⟨⟨recentered H a, by rw [recentered_eq]; exact (L.P.defect H e).property⟩, by
    apply Subtype.ext
    change R.d2 K (recentered H a) = 0
    rw [recentered_eq, H.closed c]⟩

/-- Recentring preserves the actual relative cocycle, before quotienting. -/
theorem anchoredCycle_eq (a : R.C1) :
    L.anchoredCycle H e c a = L.cycle H e c :=
  Subtype.ext (Subtype.ext (recentered_eq H a))

/-- With the physical constraints transported, every scope retains its class. -/
theorem anchored_obstruction (a : R.C1) :
    L.class2 S H (L.anchoredCycle H e c a) = L.obstruction S H e c := by
  rw [L.anchoredCycle_eq, L.obstruction_eq]

include e in
/-- For a relative shift the changed frame itself still obeys all fixed comparisons. -/
theorem fixed_rebase (a : L.P.rel1 R) : L.P.Fixed (H.rebase a.val) := by
  rw [Closed.fixed_iff]
  change L.P.cut2 R (show R.C2 K from (H.rebase a.val).delta) = 0
  rw [H.rebase_delta, map_add, ← L.P.d1_cut, show L.P.cut1 R a.val = 0 from a.property,
    map_zero, add_zero]
  exact (L.P.fixed_iff H).mp e

/-- View the changed defect in the original relative complex. -/
def relativeCycle (a : L.P.rel1 R) : L.Z2 R :=
  ⟨⟨(H.rebase a.val).delta, (L.P.fixed_iff _).mp (L.fixed_rebase H e a)⟩, by
    apply Subtype.ext
    change R.d2 K (show R.C2 K from (H.rebase a.val).delta) = 0
    rw [H.rebase_delta, map_add, H.closed c, H.d2_d1, zero_add]⟩

/-- If the shift respects the scope, the new representative has the same class. -/
theorem relative_class (a : L.P.rel1 R) (ha : a.val ∈ L.C1 R S) :
    L.class2 S H (L.relativeCycle H e c a) = L.obstruction S H e c := by
  rw [L.obstruction_eq, ← sub_eq_zero, ← map_sub, L.class2_zero_iff]
  refine ⟨⟨a.val, ha⟩, Subtype.ext ?_⟩
  change R.d1 K a.val = (show R.C2 K from (H.rebase a.val).delta) - H.delta
  rw [H.rebase_delta, add_sub_cancel_left]

/-- In particular every relative shift preserves the full relative class. -/
theorem full_class (a : L.P.rel1 R) :
    L.class2 Set.univ H (L.relativeCycle H e c a) = L.obstruction Set.univ H e c :=
  L.relative_class H Set.univ e c a (by rw [L.C1_univ]; exact a.property)

end Layout
end SHIGURE.Ariadne
