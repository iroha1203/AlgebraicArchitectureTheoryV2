import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinFunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExecution

/-! # Detecting native path equalities for Theorem 8.6

## Implementation notes

The theory component must be checked separately. Once it agrees,
the test columns include the identity of every carrier sheaf.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open RealizationFamilies PolynomialCandidateNativePins

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (D : IndependentMarkedDiagram P T)

/-- API for Theorem 8.6. Test all module columns after identifying
the underlying theory translations. The identity column recovers
the original sheaf map even for a carrier without a global basis. -/
theorem nativeColumns_ext {X : Scheme.{u}} {A B : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (f g : A ⟶ B) (base : f.base = g.base)
    (h : ∀ M : X.Modules, PolynomialCandidateNativePins.map M f =
      PolynomialCandidateNativePins.map M g) : f = g := by
  rcases f with ⟨a, f⟩
  rcases g with ⟨b, g⟩
  change a = b at base
  subst b
  suffices f = g by cases this; rfl
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  have read := congrFun (h (A.fiber.str.carrier s)) ⟨s, 𝟙 _⟩
  simp only [PolynomialCandidateNativePins.map, Category.id_comp, Sigma.mk.injEq, heq_eq_eq,
    true_and] at read
  exact (cancel_mono (eqToHom (pullback_carrier a B.fiber s))).1 read

/-- Definition 8.5. The theory of any path of the independent diagram
is the prescribed composite, before the state equation is checked. -/
theorem originalSheafPath_base {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    ((Paths.lift D.originalEdges).map p).base = ObjectProperty.homMk
      (Theory.ofInterpretation (diagramPathInterpretation P.shape P.theory P.interpretation p)) := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    change (((Paths.lift D.originalEdges).map p) ≫ (D.originalEdges.map e)).base = _
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, ih]
    rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
