import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateReadingMarkedArrow
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateUnitRoute

/-! # Unit of two identified readings

## Implementation notes

State the comparison using the two actual readings before
specializing the identification to bounded models.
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

variable {O : I → Type w} (M L : ∀ i, O i → IndependentLawfulObjects (P := P) T i)
    (D : Σ i, O i)
local notation "F" => Diagrams.diagram (ofIndependentDiagrams (alignment := same) M) (Sigma.fst D) (Sigma.snd D)
local notation "G" => Diagrams.diagram (ofIndependentDiagrams (alignment := same) L) (Sigma.fst D) (Sigma.snd D)
local notation "src" => independentNamedPins J M
local notation "dst" => independentNamedPins J L

/-- Theorem 8.6 gives the unit whenever the reading identification
is the bounded one on each vertex and transports the named
columns of Definition 8.5 along the given coefficient action. -/
def readingUnit
    (e : F ⋙ nativePolynomialPullback (𝟙 T.left) ≅ G)
    (vertical : ∀ v : S.Vertex, ∃ h, e.app ((Quotient.functor S.NamedRelation).obj v) = eqToIso h)
    (preserved : ∀ (n : ℕ) (v : S.Vertex) (p : ((src).names n v).obj D.1),
      map (Marked.freeModuleSheaf T.left n) (e.hom.app ((Quotient.functor S.NamedRelation).obj v))
        (pullbackPoint (𝟙 T.left) n ((src).pin D n v p)) = (dst).pin D n v p) :=
  readingMarkedArrow J M L M D (unitRoute F G e)
    (fun v => unitRoute_base F G e ((Quotient.functor S.NamedRelation).obj v) (vertical v))
    (fun n v p => unitRoute_pin F G e ((Quotient.functor S.NamedRelation).obj v) n
      ((src).pin D n v p) ((dst).pin D n v p) (preserved n v p))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
