import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedEntries

/-! # Uniqueness of the entire marked normal form

## Implementation notes

The fixed comparison carries no information beyond its GLs.
On a fixed array the additional inverse is unique.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open SchemeDescent AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open MvPolynomial

open IndependentMarkedDiagram

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))}

/-- Theorem 8.6. The entries determine the entire marked
candidate on its given transition data and cover. -/
theorem recordedEntries_injective (decl : OriginalExtraCoordinates P T) :
    Function.Injective (recordedEntries decl) := by
  rintro ⟨⟨U, ⟨C, V, F, m⟩, o, A, f, c, p⟩, t⟩ ⟨⟨U', ⟨C', V', F', m'⟩, o', A', f', c', p'⟩, t'⟩ e
  obtain ⟨e₁, e₂⟩ := Sigma.mk.inj e
  obtain ⟨rfl, rfl, rfl⟩ := FramedTransitions.mk.inj e₁
  have h := congrFun (eq_of_heq e₂)
  have cores : C = C' := by
    funext r
    have hr : (C r).data = (C' r).data := congrArg Prod.fst (h r)
    generalize C r = x, C' r = y at hr ⊢
    cases x
    cases y
    cases hr
    rfl
  subst C'
  have marks : A = A' := by
    funext r i
    apply PolynomialIndexedEndpointMatrices.ModelBasisComparison.ext
    exact congrFun (congrArg (fun x => x.2.2) (h r)) i
  subst A'
  have units : t = t' := by
    funext r
    exact Subtype.ext (ExplicitAffineAtlas.chartWitness_unique _ r _ _)
  subst t'
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
