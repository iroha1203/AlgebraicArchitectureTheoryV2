import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafVertex

/-! # Arbitrary pullback of a selected sheaf vertex

## Implementation notes

Use the commuting square of the original sheaf theory family before
transporting the proof fields of the selected equations.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))

attribute [local instance] FixedShared.emptyTheoryRelIsEmpty FixedShared.emptyTheoryPartialIsEmpty

variable {X Y : Scheme.{u}} {v : P.shape.Vertex}
    (A : SheafPolynomialModel X (P.theory v) (P.rank v) (P.degree v).toSheaf)

/-- Theorem 8.6, step 5. For every scheme morphism the sheaf model
obtained by restricting the names from Construction 7.5 commutes
with coefficient change. No hypothesis on flatness is used. -/
theorem selectedSheafVertex_pullback (f : Y ⟶ X) :
    (selectedSheafVertex P U A).pullback f = selectedSheafVertex P U (A.pullback f) := by
  apply SheafPolynomialModel.ext
  exact congrArg LocallyFreePolynomialModels.str
    (LocallyFreePolynomialModels.pullback_interpretation f
      ((Selected.names (U v)).toInterpretation (T := P.theory v))
      (LocallyFreePolynomialModels.ofBounded A))

/-- API for Theorem 8.6. On an affine test the natural structure
read in the pulled frames depends only on the model and those frames.
The heterogeneous equality allows the carrier family in their types to vary. -/
theorem specStructure_eq {S : Theory.{u}} [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    {R : Type u} [CommRing R] {m : S.signature.SortType → ℕ}
    (d : PrimitiveDegreeBounds S.signature)
    {B C : SheafPolynomialModel (Spec (.of R)) S m d.toSheaf}
    (e : B = C)
    (b : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ B.str.carrier s)
    (c : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ C.str.carrier s)
    (frames : HEq b c) :
    (SheafPolynomialModel.toSpecNaturalModel (T := S) (rank := m) (R := R) d B b).val =
      (SheafPolynomialModel.toSpecNaturalModel (T := S) (rank := m) (R := R) d C c).val := by
  subst C
  cases eq_of_heq frames
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
