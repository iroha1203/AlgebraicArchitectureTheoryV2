import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentDetection

/-! # Recovery of fixed and admissible interpretations and maps in (13.1) -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index]
  {h : Filtered c} (s : Limits.Cone (diagram h))

variable (T : Tests P) (R : Rules.{u,v} P)

/-- Fixed data and local rules are preserved and reflected on objects. -/
theorem recover_fixed (hv : R.visible c) (A : s.pt) :
    fixed T ((recover s).obj A) ∧ R.accepts ((recover s).obj A) ↔
      ∀ i, fixed T ((leg s i).obj A) ∧ R.accepts ((leg s i).obj A) := by
  rw [fixed_iff T c,R.accepts_iff hv,← forall_and]
  apply forall_congr'
  intro i
  rw [← recover_at s i]
  rfl

/-- The same two directions apply to every map of the source category. -/
theorem recover_allowed (hv : R.visible c) {A B : s.pt} (f : A ⟶ B) :
    fixedMap T ((recover s).map f) ∧ R.allows ((recover s).map f) ↔
      ∀ i, fixedMap T ((leg s i).map f) ∧ R.allows ((leg s i).map f) := by
  rw [fixedMap_iff T c,R.allows_iff hv,← forall_and]
  apply forall_congr'
  intro i
  rw [← recover_at s i]
  rfl

end SHIGURE.Fragments
