import Formal.SHIGURE.Part4.Ariadne.RuleRecordGroupoid

/-! # Pinning and all comparisons of admissible records in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {Base : Type i} [Category.{j} Base] {D : Type m} [Category.{n} D]
  {p : E ⥤ Base} {q : Base ⥤ D} {X : V → E}
  {K : Cells V} {R : Selection p q X} {L : Layout K} {S : Set L.Candidate}
  {H : Frame K R} {W : Type s}

namespace ActionRule.Comparison
open ActionData
variable {A B : Record H L S W}

/-- Equivariance and preservation of the origin fix the whole carrier at a fixed vertex. -/
theorem app_fixed (f : Comparison A B) (x : V) (hx : x ∈ L.P.vertices) (b : R.A x) :
    f.raw.app x b = b := by
  have h : f.raw.offset x = 0 := f.pointed x hx
  rw [f.raw.translation, h, add_zero]

/-- A comparison transports both pinning tests, even before the face tests are imposed. -/
theorem pinned (f : Comparison A B) (a : Pinned R L S A.op) : Pinned R L S B.op := by
  constructor
  · intro e he b
    obtain ⟨hs, ht⟩ := L.P.edge e he
    have h := f.raw.square e b
    rw [f.app_fixed _ ht, f.app_fixed _ hs, a.1 e he] at h
    exact h.symm
  · intro e he b
    obtain ⟨x, rfl⟩ := (f.raw.bijective e.val.1).surjective b
    have h := f.raw.square e.val x
    rw [a.2 e he, f.reference e he] at h
    exact h.symm

/-- On admissible endpoints the square for a forbidden operation already gives the
reference square, with no requirement that the two vertex translations vanish. -/
theorem reference_of_allowed (a : Allowed H L S A.op) (b : Allowed H L S B.op)
    (f : RegularMap R A.op B.op) (e : L.Candidate) (he : e ∉ S) (x : R.A e.val.1) :
    f.app e.val.2.1 (R.edgeRho e.val x) = R.edgeRho e.val (f.app e.val.1 x) := by
  have h := f.square e.val x
  rw [a.pinned.2 e he, b.pinned.2 e he] at h
  exact h

/-- Between admissible records the comparison groupoid retains exactly all regular maps
preserving the marked origins. Both directions keep the component functions unchanged. -/
def pointedEquiv (a : Allowed H L S A.op) (b : Allowed H L S B.op) :
    Comparison A B ≃ {f : RegularMap R A.op B.op // f.Pointed L} where
  toFun f := ⟨f.raw, f.pointed⟩
  invFun f := ⟨f.val, f.property, reference_of_allowed a b f.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

end ActionRule.Comparison
end SHIGURE.Ariadne
