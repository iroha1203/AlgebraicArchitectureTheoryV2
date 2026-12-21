import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRecords

/-! # Rejected records and a change of names (Equation 22.5)

## Implementation notes

The comparison invariance of Definition 8.1 is stronger than requiring
a round trip only on admitted objects. Apply it at every raw record to
the unit of the actual equivalence. This gives both directions even for a
rejected or never-generated output. When comparison conditions are stricter
than those of Definition 8.1 one also checks the unit comparison itself.
-/

noncomputable section

universe u v w z r

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory ConstrainedChanges

namespace Criteria

variable {X : Type u} [Category.{v} X] [IsGroupoid X]
  {Y : Type w} [Category.{z} Y] [IsGroupoid Y] (t : Criteria X) (N : X ≌ Y)

/-- Reflection on the given object, including the case of a negative answer. -/
theorem invariant_iff
    (h : ∀ {x y : X}, (x ⟶ y) → (t.objects.value x ↔ t.objects.value y)) (x : X) :
    t.objects.value x ↔ (t.read N).objects.value (N.functor.obj x) :=
  (h (N.unitIso.hom.app x)).trans (t.object_iff N _).symm

/-- Invariance supplies the object test. A separately restricted comparison
system still needs the actual comparison between the two names. -/
theorem renaming_of_invariant
    (h : ∀ {x y : X}, (x ⟶ y) → (t.objects.value x ↔ t.objects.value y))
    (keep : ∀ x, t.objects.value x → (t.arrows _ _).value (N.unitIso.hom.app x)) :
    t.Renaming N :=
  fun x hx => ⟨(t.invariant_iff N h x).mp hx, keep x hx⟩

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
  (Q : AdmissibleData R)

/-- The full comparison test of Definition 8.1(3) retains every raw comparison. -/
def rule (R : RuleData.{u,v} S) [Groupoid.{w} (R.Data S.outputType)] (Q : AdmissibleData R) :
    Criteria (R.Data S.outputType) where
  objects := Tables.read (fun x => x ∈ Q S.outputType)
  arrows _ _ := Tables.read fun _ => True
  refl _ := trivial
  trans _ _ _ _ _ _ _ := trivial
  symm _ _ _ _ := trivial

variable {D : Type z} [Groupoid.{r} D] (E : R.Data S.outputType ≌ D)

/-- The unit is one of the very comparisons under which the raw predicate is
invariant. This is (22.5) even when the two names are not equal. -/
theorem rule_iff (h : ComparisonInvariant R Q) (x : R.Data S.outputType) :
    x ∈ Q S.outputType ↔ ((rule R Q).read E).objects.value (E.functor.obj x) :=
  (rule R Q).invariant_iff E (fun g => h g) x

/-- No new comparison hypothesis is needed for the full groupoid of Definition 8.1. -/
theorem rule_renaming (h : ComparisonInvariant R Q) : (rule R Q).Renaming E :=
  (rule R Q).renaming_of_invariant E (fun g => h g) (fun _ _ => trivial)

/-- The round-trip comparison also gives recovery of every admitted arrow. -/
theorem rule_equivalence (h : ComparisonInvariant R Q) :
    ((rule R Q).reading E (rule_renaming Q E h)).IsEquivalence :=
  (rule R Q).isEquivalence E _

end Criteria

end SHIGURE.Reconstruction.Relative
