import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsForget

/-! # Semantic locality for a fixed cover in Definition 10.7

## Implementation notes

The target of the restriction is the groupoid of compatible local
records with their comparison arrows. The predicate there tests the
local conditions. Keep both directions of the test and transport
along local identifications, so reflection applies to any chosen
reconstruction. No assertion about generation by expressions occurs.
-/

noncomputable section
namespace SHIGURE.EvaluatedDescent
open CategoryTheory Reconstruction
universe u v w t i j k l m n p q
variable {C : Type u} [Groupoid.{v} C] {D : Type w} [Groupoid.{t} D]

/-- Definition 10.7 applied to the restriction of semantic records, or to
the restriction on evaluations with their full groupoid of comparisons. -/
structure Local (R : C ⥤ D) (P : ObjectProperty C) (Q : ObjectProperty D) : Prop where
  /-- Objects and every comparison descend. -/
  records : R.IsEquivalence
  /-- Membership depends only on the isomorphism class of local records. -/
  transport : ∀ {X Y}, (X ≅ Y) → Q X → Q Y
  /-- Preservation and detection of the condition by restriction. -/
  test : ∀ X, P X ↔ Q (R.obj X)

namespace Local
variable {R : C ⥤ D} {P : ObjectProperty C} {Q : ObjectProperty D}
  (h : Local R P Q)
include h

/-- Global comparison invariance follows from the local tests. -/
theorem invariant {X Y : C} (f : X ≅ Y) (hx : P X) : P Y :=
  (h.test Y).mpr (h.transport (R.mapIso f) ((h.test X).mp hx))

/-- Any reconstructed record satisfies the condition exactly when the
specified compatible local records do. -/
theorem recovered {X : D} (L : Lift R X) : P L.obj ↔ Q X :=
  (h.test L.obj).trans ⟨h.transport L.localIso, h.transport L.localIso.symm⟩

/-- Restriction on the independent full subgroupoids of admissible records. -/
abbrev allowed := TensorLaws.restrict R P Q h.test

/-- Admissibility retains effective descent on objects and all arrows. -/
theorem effective : h.allowed.IsEquivalence := by
  letI := h.records
  exact TensorLaws.restrict_isEquivalence R P Q h.test h.transport

/-- A chosen reconstruction retains its identification when admission is imposed. -/
def recover (U : ∀ X, Lift R X) (X : Q.FullSubcategory) : Lift h.allowed X :=
  checked P Q h.test h.transport U X

end Local
end SHIGURE.EvaluatedDescent
