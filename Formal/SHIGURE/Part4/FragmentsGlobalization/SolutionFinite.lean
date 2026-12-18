import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionCone

/-! # Tychonoff and the finite intersection property in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Limits
variable {J : Type u} [Category.{w} J] (F : J ⥤ Type v)

/-- Each condition is a closed equalizer of two continuous functions
on the product of discrete spaces. -/
theorem closed [∀ i, TopologicalSpace (F.obj i)] [∀ i, DiscreteTopology (F.obj i)]
    (e : Edge J) : IsClosed (condition F e) :=
  isClosed_eq ((continuous_of_discreteTopology (f := F.map e.2.2)).comp
    (continuous_apply e.1)) (continuous_apply e.2.1)

variable [IsCofiltered J] [∀ i, Nonempty (F.obj i)] [∀ i, Finite (F.obj i)]

/-- Compactness of the product gives an actual choice compatible
with all arrows at once. -/
theorem compatible : F.sections.Nonempty := by
  letI : ∀ i, TopologicalSpace (F.obj i) := fun _ => ⊥
  letI : ∀ i, DiscreteTopology (F.obj i) := fun _ => ⟨rfl⟩
  haveI : ∀ i, CompactSpace (F.obj i) := fun _ => inferInstance
  haveI : CompactSpace (∀ i, F.obj i) := inferInstance
  rw [sections_eq]
  exact CompactSpace.iInter_nonempty (closed F) (finite_intersection F)

/-- In the universe in which the ordinary Type limit exists this gives
an element of that limit itself. -/
theorem nonempty_limit [HasLimit F] : Nonempty (limit F) :=
  ⟨(Types.limitEquivSections F).symm (compatible F).to_subtype.some⟩

end SHIGURE.Solutions
