import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentFinite
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentTowerLimit

/-! # Fixed and admissible maps on the smaller index families in Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
variable {c : DeclarationCover U} [Preorder c.Index]
  (h : Filtered c) {a : ℕ → c.Index} (ha : Monotone a) (hs : ∀ i, ∃ n, i ≤ a n)

attribute [local instance] finiteOrder stageOrder

/-- Evaluate the comparison isomorphism at the canonical cone, then
identify the projection with the ordinary restriction of the map. -/
theorem checked (T : Tests P) (R : Rules.{u,v} P) (p : Limits.IsLimit (cone h))
    (hv : R.visible c) {A B : Native U} (f : A ⟶ B) :
    fixedMap T f ∧ R.allows f ↔
      ∀ i, fixedMap T ((Selected.modelRestriction (c.subset i)).map f) ∧
        R.allows ((Selected.modelRestriction (c.subset i)).map f) := by
  rw [comparison_allowed _ T R p hv]
  apply forall_congr'
  intro i
  rw [← read_leg _ p i]
  rfl

omit [Preorder c.Index] in
/-- Tests on a finite set of references are all detected by finite stages. -/
theorem finite_maps (hc : FiniteFragment.HasFiniteClosure U) (T : Tests P)
    (R : Rules.{u,v} P) (hf : ∀ i, (R.support i).declarations.Finite)
    {A B : Native U} (f : A ⟶ B) :
    fixedMap T f ∧ R.allows f ↔
      ∀ F : FiniteFragment U,
        fixedMap T ((Selected.modelRestriction F.inside).map f) ∧
        R.allows ((Selected.modelRestriction F.inside).map f) := by
  exact checked _ T R (finiteLimit hc) (finite_visible hc R hf) f

include h ha hs in
/-- The cofinal sequence also works for rules with infinite support if
each support is visible at some original stage. -/
theorem tower_maps (T : Tests P) (R : Rules.{u,v} P) (hv : R.visible c)
    {A B : Native U} (f : A ⟶ B) :
    fixedMap T f ∧ R.allows f ↔
      ∀ n, fixedMap T ((Selected.modelRestriction (c.subset (a n))).map f) ∧
        R.allows ((Selected.modelRestriction (c.subset (a n))).map f) := by
  have k := checked _ T R (towerLimit h ha hs) (tower_visible h hs R hv) f
  exact k.trans ⟨fun j n => j ⟨n⟩,fun j n => j n.down⟩

end SHIGURE.Fragments
