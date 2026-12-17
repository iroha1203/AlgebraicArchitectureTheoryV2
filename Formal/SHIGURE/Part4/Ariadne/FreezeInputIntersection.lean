import Formal.SHIGURE.Part4.Ariadne.FreezeInputData

/-! # The intersections for scope freezing in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) {S T : Set L.Candidate} (i : S ⊆ T)

/-- The smaller image is exactly the changes supported in the smaller scope. -/
theorem image_changes :
    (changes L R S).map (L.inc1 R i) = changes L R T ⊓ allowed L R i := by
  ext x
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨(reflect_change L R i b).mpr hb, b, rfl⟩
  · rintro ⟨hb,b,rfl⟩
    exact ⟨b, (reflect_change L R i b).mp hb, rfl⟩

/-- The face equation has the same values before and after inclusion. -/
theorem reflect_closed (x : L.C1 R S) :
    L.inc1 R i x ∈ closed L R T ↔ x ∈ closed L R S := by
  change L.d1 R T (L.inc1 R i x) = 0 ↔ L.d1 R S x = 0
  rw [L.d1_inc1 R i]

/-- In ambient coordinates the smaller cocycles are Z intersected with U. -/
theorem image_closed :
    (closed L R S).map (L.inc1 R i) = closed L R T ⊓ allowed L R i := by
  ext x
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨(reflect_closed L R i b).mpr hb, b, rfl⟩
  · rintro ⟨hb,b,rfl⟩
    exact ⟨b, (reflect_closed L R i b).mp hb, rfl⟩

end SHIGURE.Ariadne.Freeze
