import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisData

/-! # Restoring every orientation after selecting a direction in Theorem 10.6

## Implementation notes

Use a dependent family of isomorphisms on the original index type.
An index equal to the selected direction has to be transported in the
corresponding overlap category. The two evaluation formulas isolate
this equality transport before we check the mixed squares.
-/

noncomputable section
namespace SHIGURE.Transition.Residual
open CategoryTheory
universe w u v a b c d e f g h l m
variable {C : Type u} [Category.{v} C]
  {I : Type w} {E : I → Type c} [∀ i, Category.{d} (E i)]
  {r s : ∀ i, C ⥤ E i}
  {J : ∀ i j : I, i ≠ j → Type g} [∀ i j ne, Category.{h} (J i j ne)]
  (V : ∀ i, ObjectProperty (Data (r i) (s i)))
  (W : ∀ i j ne, Face (r i) (s i) (r j) (s j) (J i j ne)) (i : I)
variable {V W i} (X : Separated V W i)

/-- Insert the selected transition into the given family. -/
def restoreEdge (j : I) : (r j).obj X.obj.obj ≅ (s j).obj X.obj.obj := by
  classical
  by_cases h : j = i
  · subst j
    exact X.obj.θ
  · exact Pi.isoApp X.obj.η ⟨j, h⟩

/-- The selected component is exactly the horizontal isomorphism. -/
theorem restoreEdge_self : restoreEdge X i = X.obj.θ := by
  simp [restoreEdge]

/-- Every other component is its original vertical isomorphism. -/
theorem restoreEdge_rest (j : Rest i) : restoreEdge X j.val = Pi.isoApp X.obj.η j := by
  simp [restoreEdge, j.property]

/-- Recover the two ordered conditions from one incident face. -/
theorem incident_both (j : Rest i) :
    (W i j.val j.property.symm).grid.Mixed X.obj.θ (Pi.isoApp X.obj.η j) ∧
    (W j.val i j.property).grid.Mixed (Pi.isoApp X.obj.η j) X.obj.θ :=
  (Face.incident_iff _ _ _ _).mp
    ((Face.mixed_iff (incident W i) (X := X.obj.obj) X.obj.θ X.obj.η).mp X.obj.mixed j)

/-- All pairs of distinct directions, including both orders of the selected one. -/
theorem restore_mixed (j k : I) (ne : j ≠ k) :
    (W j k ne).grid.Mixed (restoreEdge X j) (restoreEdge X k) := by
  by_cases hj : j = i
  · subst j
    rw [restoreEdge_self, restoreEdge_rest X ⟨k, ne.symm⟩]
    exact (incident_both X ⟨k, ne.symm⟩).1
  by_cases hk : k = i
  · subst k
    rw [restoreEdge_self, restoreEdge_rest X ⟨j, ne⟩]
    exact (incident_both X ⟨j, ne⟩).2
  rw [restoreEdge_rest X ⟨j, hj⟩, restoreEdge_rest X ⟨k, hk⟩]
  exact X.property.2.2 ⟨j, hj⟩ ⟨k, hk⟩ (fun h => ne (congrArg Subtype.val h))

/-- Restore the datum on the original directions with the local objects fixed. -/
def restore : (valid V W).FullSubcategory := by
  refine ⟨⟨X.obj.obj, Pi.isoMk (restoreEdge X)⟩, ?_, restore_mixed X⟩
  intro j
  change V j ⟨X.obj.obj, restoreEdge X j⟩
  by_cases hj : j = i
  · subst j
    rw [restoreEdge_self]
    exact X.property.1
  rw [restoreEdge_rest X ⟨j, hj⟩]
  exact X.property.2.1 ⟨j, hj⟩

end SHIGURE.Transition.Residual
