import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedComparisons

/-! # Detecting a transported native indexed comparison -/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedNativeComparisons

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

variable {R I : Type u} [CommRing R] [Groupoid.{u} I]
  {Q : FiniteDiagramPresentation.{u}} {T : TheoryIndex (I := I) Q}
  {O : I → Type w} {N : NativeData (R := R) T O}

namespace Comparison

/-- Across equal endpoints, the original index map and vertex maps
determine the full native comparison. -/
theorem hext {D E D' E' : Object (O := O)} (left : D = D') (right : E = E')
    {f : Comparison T N D E} {g : Comparison T N D' E'}
    (index : HEq f.index g.index)
    (vertices : ∀ v, HEq (f.vertexIso v).hom (g.vertexIso v).hom) : HEq f g := by
  cases left
  cases right
  exact heq_of_eq (Comparison.ext (eq_of_heq index)
    (funext fun v => Iso.ext (eq_of_heq (vertices v))))

end Comparison

end SHIGURE.ConstrainedChanges.PolynomialIndexedNativeComparisons
