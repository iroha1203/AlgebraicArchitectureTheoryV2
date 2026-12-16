import Mathlib.GroupTheory.QuotientGroup.Defs

/-! # Cohomology of two successive maps in Theorem 11.5

## Implementation notes

Use the quotient of the kernel by the range of the map to cycles.
This gives a common API for both degrees and for the complexes
obtained by restriction. Each class has an actual cycle as a
representative, and equality is tested by an actual cochain.
-/

noncomputable section
namespace SHIGURE.Ariadne.Cohomology
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (d : A →+ B) (e : B →+ C) (z : ∀ a, e (d a) = 0)

/-- The first map lands in cycles by the complex identity. -/
def intoCycles : A →+ e.ker where
  toFun a := ⟨d a, z a⟩
  map_zero' := Subtype.ext (map_zero d)
  map_add' a b := Subtype.ext (map_add d a b)

/-- The group of cycles modulo the image from the preceding degree. -/
abbrev GroupAt := e.ker ⧸ (intoCycles d e z).range

/-- Class of a cycle. -/
def cls : e.ker →+ GroupAt d e z := QuotientAddGroup.mk' _

/-- Every cohomology class has a cycle representative. -/
theorem onto : Function.Surjective (cls d e z) := QuotientAddGroup.mk'_surjective _

/-- A cycle represents zero exactly when it comes from the previous degree. -/
theorem zero_iff (b : e.ker) : cls d e z b = 0 ↔ ∃ a, d a = b.val := by
  change (b : GroupAt d e z) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨fun ⟨a, h⟩ => ⟨a, congrArg Subtype.val h⟩,
    fun ⟨a, h⟩ => ⟨a, Subtype.ext h⟩⟩

/-- Equality of classes is measured by the signed difference of cycles. -/
theorem eq_iff (a b : e.ker) :
    cls d e z a = cls d e z b ↔ ∃ x, d x = a.val - b.val := by
  rw [← sub_eq_zero, ← map_sub, zero_iff]
  rfl

end SHIGURE.Ariadne.Cohomology
