import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentLocality
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalDetection
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalTransport
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalRules

/-! # Effective descent of primitive admissible records in Definition 10.7

## Implementation notes

The primitive restriction is postcomposition. Its target includes
the descent comparisons, so each local edge is required to be compatible
with the vertex data. Test the actual output type of the rules, allowing
the same construction to be used for both the change and evaluation legs.
-/

noncomputable section
namespace SHIGURE.PrimitiveLocal
open CategoryTheory EvaluatedDescent ConstrainedChanges
universe u v w t i j
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]
variable (H : Tests J) (R : A ⥤ B) [R.IsEquivalence]
  (P : J → ObjectProperty A) (Q : J → ObjectProperty B)
  (detect : ∀ j X, P j X ↔ Q j (R.obj X))
  (stable : ∀ j {X Y}, (X ≅ Y) → Q j X → Q j Y)

include detect stable in
/-- The vertex tests suffice for locality on whole records with witnesses. -/
theorem locality : Local (DiagramDescent.diagrams J R) (accepts H P) (accepts H Q) where
  records := DiagramDescent.effective R J
  transport := transport H Q stable
  test := test H R P Q detect

/-- The actual Chapter 8 output groupoid is the groupoid of record comparisons. -/
abbrev output : Groupoid ((rules H P).Data shape.outputType) :=
  inferInstanceAs (Groupoid (Record J A))

attribute [local instance] output
include detect stable in
/-- The admissibility predicate is invariant under every semantic comparison. -/
theorem invariant : ComparisonInvariant (rules H P) (admissible H P) := by
  intro X Y f
  have h := locality H R P Q detect stable
  exact ⟨h.invariant (asIso f), h.invariant (asIso f).symm⟩

/-- The descent functor on the actual independent admissible groupoids. -/
def comparison :
    AdmissibleGroupoid (rules H P) (admissible H P) ⥤
      AdmissibleGroupoid (rules H Q) (admissible H Q) :=
  (locality H R P Q detect stable).allowed

/-- All admissible records and all their comparisons descend. -/
theorem effective : (comparison H R P Q detect stable).IsEquivalence :=
  (locality H R P Q detect stable).effective

end SHIGURE.PrimitiveLocal
