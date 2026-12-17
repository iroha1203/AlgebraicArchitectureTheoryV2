import Formal.SHIGURE.Part4.Ariadne.ClassifyRelax

/-! # The ambient subgroups of Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) {S T : Set L.Candidate} (i : S ⊆ T)

/-- The subgroup U of corrections that obey the smaller scope. -/
abbrev allowed := (L.inc1 R i).range

/-- The subgroup G of changes due to reidentification in the larger scope. -/
abbrev changes (T : Set L.Candidate) := (L.d0 R T).range

/-- The subgroup Z of closed corrections in the larger scope. -/
abbrev closed (T : Set L.Candidate) := L.Z1 R T

/-- Membership in U tests the original edge coordinates. -/
theorem mem_allowed (x : L.C1 R T) : x ∈ allowed L R i ↔ x.val ∈ L.C1 R S := by
  constructor
  · rintro ⟨h,rfl⟩
    exact h.property
  · intro h
    exact ⟨⟨x.val,h⟩, rfl⟩

/-- The inverse image defining the vertex condition allows a label in
the smaller scope as soon as its change belongs to U. -/
theorem lift_vertex (b : L.C0 R T) (h : L.d0 R T b ∈ allowed L R i) :
    ∃ c, L.inc0 R i c = b :=
  ⟨⟨b.val, b.property.1, (mem_allowed L R i _).mp h⟩, rfl⟩

/-- A permitted correction is a change in the smaller scope whenever it
is a change in the ambient scope. -/
theorem reflect_change (x : L.C1 R S) :
    L.inc1 R i x ∈ changes L R T ↔ x ∈ changes L R S := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨c,rfl⟩ := lift_vertex L R i b ⟨x,hb.symm⟩
    exact ⟨c,L.inc1_injective R i hb⟩
  · rintro ⟨b,rfl⟩
    exact ⟨L.inc0 R i b, rfl⟩

end SHIGURE.Ariadne.Freeze
