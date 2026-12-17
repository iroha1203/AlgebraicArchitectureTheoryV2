import Formal.SHIGURE.Part4.Ariadne.FreezeInputInjection
import Formal.SHIGURE.Part4.Ariadne.FreezeInputQuotient
import Formal.SHIGURE.Part4.Ariadne.FreezeQuotData

/-! # The two integral projections in the actual scoped complex -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} {S T : Set L.Candidate} (i : S ⊆ T) (H : Frame K R)

/-- The full projection for a pair of nested scopes. -/
def whole (T : Set L.Candidate) :
    Projection (AddSubgroup.toIntSubmodule (changes L R T))
      (AddSubgroup.toIntSubmodule (closed L R T)) (L.H1 T H) where
  le := by
    rintro _ ⟨b,rfl⟩
    exact L.d1_d0 T H b
  q := (L.class1 T H).toIntLinearMap
  onto := Cohomology.onto _ _ _
  zero z := L.class1_zero_iff T H z

/-- The smaller projection uses the two intersections in Theorem 11.23. -/
def smaller :
    Projection (AddSubgroup.toIntSubmodule (changes L R T) ⊓
      AddSubgroup.toIntSubmodule (allowed L R i))
      (AddSubgroup.toIntSubmodule (closed L R T) ⊓ AddSubgroup.toIntSubmodule (allowed L R i))
      (L.H1 S H) where
  le := inf_le_inf (whole L H T).le le_rfl
  q := (project L i H).toIntLinearMap
  onto := project_onto L i H
  zero z := by
    change z ∈ (project L i H).ker ↔ _
    rw [kernel L i H]
    rfl

/-- The actual map on H¹ respects the chosen projections, with no
choice of representatives in the target. -/
theorem integral_square (z : numerator L R i) :
    (L.incH1 H i).toIntLinearMap ((smaller L i H).q z) =
      (whole L H T).q ⟨z.val,z.property.1⟩ := rfl

end SHIGURE.Ariadne.Freeze
