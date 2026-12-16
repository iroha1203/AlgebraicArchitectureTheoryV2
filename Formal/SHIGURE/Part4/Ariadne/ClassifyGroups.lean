import Formal.SHIGURE.Part4.Ariadne.ClassifyQuotient
import Formal.SHIGURE.Part4.Ariadne.ScopeNaturality

/-! # The three groups and the specified obstruction of Theorem 11.5

## Implementation notes

The three groups use the actual maps of (11.4). Only the construction
of the specified class requires fixed comparisons and coherence.
The group of face cycles does not depend on permissions.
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
variable (L : Layout K) (R : Selection p q X) (S : Set L.Candidate)

/-- Degree zero of the relative complex, before choosing permissions. -/
abbrev fixedH0 := (L.P.rd0 R).ker

/-- The group of stabilizers in degree zero of (11.5). -/
abbrev H0 := (L.d0 R S).ker

/-- The scoped kernel is tested by the original vertex differential. -/
theorem mem_H0 (b : L.C0 R S) : b ∈ L.H0 R S ↔ R.d0 b.val = 0 :=
  ⟨fun e => congrArg Subtype.val (show L.d0 R S b = 0 from e), fun e => Subtype.ext e⟩

/-- Fixed vertex cochains are cocycles by the same ambient test. -/
theorem mem_fixedH0 (b : L.P.rel0 R) : b ∈ L.fixedH0 R ↔ R.d0 b.val = 0 :=
  ⟨fun e => congrArg Subtype.val (show L.P.rd0 R b = 0 from e), fun e => Subtype.ext e⟩

/-- The closed edge corrections in (11.5). -/
abbrev Z1 := (L.d1 R S).ker

/-- The closed face cochains, common to every permission set. -/
abbrev Z2 := (L.d2 R).ker

variable {R} (H : Frame K R)

/-- Degree one of the scoped relative complex. -/
abbrev H1 := Cohomology.GroupAt (L.d0 R S) (L.d1 R S) (L.d1_d0 S H)

/-- Degree two of the scoped relative complex. -/
abbrev H2 := Cohomology.GroupAt (L.d1 R S) (L.d2 R) (L.d2_d1 S H)

/-- Class of an edge cocycle. -/
abbrev class1 : L.Z1 R S →+ L.H1 S H :=
  Cohomology.cls (L.d0 R S) (L.d1 R S) (L.d1_d0 S H)

/-- Class of a face cocycle. -/
abbrev class2 : L.Z2 R →+ L.H2 S H :=
  Cohomology.cls (L.d1 R S) (L.d2 R) (L.d2_d1 S H)

/-- Zero test for the first quotient in (11.5). -/
theorem class1_zero_iff (z : L.Z1 R S) :
    L.class1 S H z = 0 ↔ ∃ b, L.d0 R S b = z.val :=
  Cohomology.zero_iff _ _ _ z

/-- Zero test for the obstruction group in (11.5). -/
theorem class2_zero_iff (z : L.Z2 R) :
    L.class2 S H z = 0 ↔ ∃ h, L.d1 R S h = z.val :=
  Cohomology.zero_iff _ _ _ z

/-- The actual closed relative defect. -/
def cycle (e : L.P.Fixed H) (a : H.Coherent) : L.Z2 R :=
  ⟨L.P.defect H e, L.P.defect_closed H e a⟩

/-- The specified obstruction, with the positive sign in (11.5). -/
def obstruction (e : L.P.Fixed H) (a : H.Coherent) : L.H2 S H :=
  L.class2 S H (L.cycle H e a)

/-- The representative of the specified obstruction retains the original face values. -/
theorem cycle_val (e : L.P.Fixed H) (a : H.Coherent) :
    (L.cycle H e a).val.val = H.delta := rfl

/-- The specified class uses the original positive defect. -/
theorem obstruction_eq (e : L.P.Fixed H) (a : H.Coherent) :
    L.obstruction S H e a = L.class2 S H (L.cycle H e a) := rfl

end Layout
end SHIGURE.Ariadne
