import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIdentityMarkedArrow

/-! # Realizing a comparison between readings of one label

## Implementation notes

Keep the same label for both readings while constructing the
actual comparison in the full groupoid of Definition 8.5.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U V : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)

variable {O : I → Type w} (M : ∀ i, O i → IndependentLawfulObjects (P := P) U i)
    (L R : ∀ i, O i → IndependentLawfulObjects (P := P) T i)
    (D : Σ i, O i)

local notation "LeftRows" => ofIndependentDiagrams (alignment := same) L
local notation "RightRows" => ofIndependentDiagrams (alignment := same) R
local notation "lPins" => independentNamedPins J L
local notation "rPins" => independentNamedPins J R

/-- Realize the comparison of two readings in Theorem 8.6 over
the identity translation. Both use the same names of Definition 8.5. -/
def readingMarkedArrow
    (e : (LeftRows).diagram D.1 D.2 ≅ (RightRows).diagram D.1 D.2)
    (vertical : ∀ v : S.Vertex, ∃ h, (e.hom.app ((Quotient.functor S.NamedRelation).obj v)).base = eqToHom h)
    (preserved : ∀ (n : ℕ) (v : S.Vertex) (p : ((independentNamedPins J M).names n v).obj D.1),
      map (Marked.freeModuleSheaf T.left n) (e.hom.app ((Quotient.functor S.NamedRelation).obj v))
        ((lPins).pin D n v p) = (rPins).pin D n v p) :
    letI := independentLawfulGroupoid J T
    {a : (⟨D.1, L D.1 D.2⟩ : Σ i, IndependentLawfulObjects (P := P) T i) ⟶ ⟨D.1, R D.1 D.2⟩ //
      a.val.index = 𝟙 D.1 ∧ a.val.whole = e} :=
  ⟨identityMarkedArrow J D.1 (L D.1 D.2) (R D.1 D.2) e vertical preserved, rfl, rfl⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
