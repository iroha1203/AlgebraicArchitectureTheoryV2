import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTestColumns

/-! # Moving a local column square through vertex isomorphisms

## Implementation notes

Treat the original and restricted columns first, independently
of their construction by matrix evaluation.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndependent.IndependentMarkedDiagram PolynomialCandidateNativePins

variable {X Y : Scheme.{u}} {A B C D : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (q : Y ⟶ X)

local notation "pull" => nativePolynomialPullback q

/-- Theorem 8.6. A commuting square at a vertex of Definition 8.5
can be read at a test after replacing both presentations. -/
theorem throughVertexSquare {A' B' : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (u : A' ≅ A) (v : B' ≅ B) (a : A' ⟶ B') (b : A ⟶ B) (g : C ⟶ D)
    (sq : a ≫ v.hom = u.hom ≫ b) (N : Y.Modules)
    (ι : Points N ((pull).obj A) → Points N ((pull).obj C))
    (κ : Points N ((pull).obj B) → Points N ((pull).obj D))
    (comm : ∀ x, κ (PolynomialCandidateNativePins.map N ((pull).map b) x) =
      PolynomialCandidateNativePins.map N ((pull).map g) (ι x))
    (p : Points N ((pull).obj A')) :
    (κ ∘ PolynomialCandidateNativePins.map N ((pull).map v.hom))
        (PolynomialCandidateNativePins.map N ((pull).map a) p) =
      PolynomialCandidateNativePins.map N ((pull).map g)
        ((ι ∘ PolynomialCandidateNativePins.map N ((pull).map u.hom)) p) := by
  have eq := congrArg (fun h => PolynomialCandidateNativePins.map N ((pull).map h) p) sq
  simp only [CategoryTheory.Functor.map_comp, PolynomialCandidateNativePins.map_comp,
    Function.comp_apply] at eq
  exact (congrArg κ eq).trans (comm _)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
