import Formal.SHIGURE.Part4.Ariadne.FreezeSupportData

/-! # The frozen projection and the actual inclusion of allowed corrections -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) {S T : Set L.Candidate} (i : S ⊆ T)

/-- The frozen projection kills precisely the corrections still allowed. -/
theorem retain_zero (x : L.C1 R T) :
    retain L R T (frozen L S T) x = 0 ↔ x ∈ allowed L R i := by
  rw [mem_allowed]
  constructor
  · intro hx
    refine ⟨x.property.1, fun e he => ?_⟩
    by_cases ht : e ∈ T
    · have h := congrFun (congrArg Subtype.val hx) e.val
      simpa [retain_apply, mem_frozen, he, ht] using h
    exact x.property.2 e ht
  · intro hx
    apply Subtype.ext
    funext e
    by_cases he : e ∈ frozen L S T
    · obtain ⟨f,hf,rfl⟩ := he
      simp [retain_apply,hx.2 f hf.2]
    simp [retain_apply,he]

/-- A functional descends to the frozen coordinates if and only if it
is insensitive to every correction in the smaller scope. -/
theorem reads_frozen {A : Type*} [AddCommGroup A] (χ : L.C1 R T →+ A) :
    (∀ x ∈ allowed L R i, χ x = 0) ↔
      ∀ x, χ x = χ (retain L R T (frozen L S T) x) := by
  constructor
  · intro h x
    rw [← sub_eq_zero, ← map_sub]
    apply h
    rw [← retain_zero L R i, map_sub, retain_twice, sub_self]
  · intro h x hx
    rw [h x, (retain_zero L R i x).mpr hx, map_zero]

end SHIGURE.Ariadne.Freeze
