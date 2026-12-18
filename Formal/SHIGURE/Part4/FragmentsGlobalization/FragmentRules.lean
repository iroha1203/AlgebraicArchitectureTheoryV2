import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentMatch
import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingAssembly

/-! # Local conditions on native models and maps in Theorem 13.2

## Implementation notes

A test can use several declarations simultaneously, even if no
single declaration depends on all of them. Visibility refers to a
whole support. Individual declaration coverage alone would miss that
condition. The fixed tests of Proposition 10.10 remain separate.
-/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

/-- An arbitrary family of tests. Each test is defined on the entire
context of its references, including any data needed by its endpoints. -/
structure Rules (P : PrimitivePresentation.{u}) where
  /-- Names of tests, with no finiteness constraint. -/
  Index : Type v
  /-- All references of one test. -/
  support : Index → DeclarationContext P
  /-- A test on the restricted interpretation. -/
  obj (i : Index) : Native (support i) → Prop
  /-- A test on the actual restricted arrow and its endpoints. -/
  map (i : Index) {A B : Native (support i)} : (A ⟶ B) → Prop

namespace Rules

variable (R : Rules.{u,v} P)

/-- Every relevant test can be read at some stage. -/
def visible (c : DeclarationCover U) : Prop :=
  ∀ i, R.support i ≤ U → ∃ j, R.support i ≤ c.piece j

/-- Check the object at each support contained in the context. -/
def accepts (A : Native U) : Prop :=
  ∀ i (a : R.support i ≤ U), R.obj i ((Selected.modelRestriction a).obj A)

/-- The corresponding test of maps includes noninvertible arrows. -/
def allows {A B : Native U} (f : A ⟶ B) : Prop :=
  ∀ i (a : R.support i ≤ U), R.map i ((Selected.modelRestriction a).map f)

/-- Cut back all visible object conditions at once. -/
theorem restrict (a : V ≤ U) {A : Native U} (h : R.accepts A) :
    R.accepts ((Selected.modelRestriction a).obj A) := by
  intro i b
  have k := h i (le_trans b a)
  rw [← Selected.modelRestriction_comp a b] at k
  exact k

/-- Cut back all visible arrow conditions at once. -/
theorem restrict_map (a : V ≤ U) {A B : Native U} {f : A ⟶ B} (h : R.allows f) :
    R.allows ((Selected.modelRestriction a).map f) := by
  intro i b
  have k := h i (le_trans b a)
  rw [← Selected.modelRestriction_comp a b] at k
  exact k

end Rules

end SHIGURE.Fragments
