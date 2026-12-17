import Formal.SHIGURE.Part4.Ariadne.FreezeInputIntersection
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Reading the subquotient of Theorem 11.23 in the original H¹ -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) {S T : Set L.Candidate} (i : S ⊆ T)

/-- The ambient numerator Z ∩ U. -/
abbrev numerator := closed L R T ⊓ allowed L R i

/-- The ambient subgroup G ∩ U regarded inside the numerator. -/
abbrev denominator :=
  (changes L R T ⊓ allowed L R i).comap (numerator L R i).subtype

/-- The actual scoped cocycle and its ambient representative have identical entries. -/
def restrict : numerator L R i ≃+ L.Z1 R S where
  toFun z := ⟨⟨z.val.val, (mem_allowed L R i z.val).mp z.property.2⟩, z.property.1⟩
  invFun z := ⟨L.inc1 R i z.val, (reflect_closed L R i z.val).mpr z.property, z.val, rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable {R} (H : Frame K R)

/-- Read the class of an ambient cocycle in the smaller scope. -/
def project : numerator L R i →+ L.H1 S H :=
  (L.class1 S H).comp (restrict L R i).toAddMonoidHom

/-- Every scoped class has an ambient representative in Z ∩ U. -/
theorem project_onto : Function.Surjective (project L i H) :=
  (Cohomology.onto (L.d0 R S) (L.d1 R S) (L.d1_d0 S H)).comp
    (restrict L R i).surjective

/-- The classes killed by the projection are exactly G ∩ U. -/
theorem kernel : (project L i H).ker = denominator L R i := by
  ext z
  change L.class1 S H (restrict L R i z) = 0 ↔
    z.val ∈ changes L R T ∧ z.val ∈ allowed L R i
  rw [L.class1_zero_iff S H, and_iff_left (show z.val ∈ allowed L R i from z.property.2)]
  exact (reflect_change L R i (restrict L R i z).val).symm

/-- Theorem 11.23. The subquotient uses the actual degree-one group of (11.5). -/
def quotient : (numerator L R i ⧸ denominator L R i) ≃+ L.H1 S H :=
  (QuotientAddGroup.quotientAddEquivOfEq (kernel L i H).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (project_onto L i H))

/-- The inclusion sends the class of an ambient representative to that same class. -/
theorem quotient_inc (z : numerator L R i) :
    L.incH1 H i (quotient L i H (QuotientAddGroup.mk z)) =
      L.class1 T H ⟨z.val,z.property.1⟩ := rfl

end SHIGURE.Ariadne.Freeze
