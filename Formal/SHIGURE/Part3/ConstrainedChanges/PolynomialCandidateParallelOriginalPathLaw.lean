import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescentExamples

/-! # The original nonlinear fixture's parallel path law in any ambient category -/

universe u v

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativeDescentGate

open CategoryTheory SemanticChanges.CompletionCandidates

/-- The original first member of the named parallel path pair. -/
abbrev leftGenerator :
    @Quiver.Hom shape.Vertex shape.quiver .source .target :=
  ⟨⟨⟨rfl, rfl⟩⟩, false⟩

/-- Generator for the path test of Definition 8.5. The true label selects the second parallel edge
whose image must match that of the first. -/
abbrev rightGenerator :
    @Quiver.Hom shape.Vertex shape.quiver .source .target :=
  ⟨⟨⟨rfl, rfl⟩⟩, true⟩

/-- The actual fixture has exactly the named comparison of its two
parallel generators. Equal images on those generators give that law. -/
theorem namedParallelPaths_of_equal_generators {C : Type u} [Category.{v} C]
    (F : shape.Vertex ⥤q C) (same : F.map leftGenerator = F.map rightGenerator) :
    shape.RespectsRelations (Paths.lift F) := by
  intro r
  cases r
  exact (Paths.lift_toPath F leftGenerator).trans
    (same.trans (Paths.lift_toPath F rightGenerator).symm)

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativeDescentGate
