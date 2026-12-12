import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateReadingMarkedArrow
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePairRoutePins

/-! # Composing the coefficient changes between readings

## Implementation notes

Use the same original label throughout. The two successive
changes and the direct one transport each original pin.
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
    (f : U ⟶ T) (g : V ⟶ U)
    {O : I → Type w} (A : ∀ i, O i → IndependentLawfulObjects (P := P) T i)
    (B : ∀ i, O i → IndependentLawfulObjects (P := P) U i)
    (C E : ∀ i, O i → IndependentLawfulObjects (P := P) V i)
    (D : Σ i, O i)

local notation "F" => Diagrams.diagram (ofIndependentDiagrams (alignment := same) A) (Sigma.fst D) (Sigma.snd D)
local notation "pA" => independentNamedPins J A
local notation "G" => Diagrams.diagram (ofIndependentDiagrams (alignment := same) B) (Sigma.fst D) (Sigma.snd D)
local notation "pB" => independentNamedPins J B
local notation "H" => Diagrams.diagram (ofIndependentDiagrams (alignment := same) C) (Sigma.fst D) (Sigma.snd D)
local notation "pC" => independentNamedPins J C
local notation "K" => Diagrams.diagram (ofIndependentDiagrams (alignment := same) E) (Sigma.fst D) (Sigma.snd D)
local notation "pE" => independentNamedPins J E
local notation "two" => pairRoute (nativePolynomialPullback f.left) (nativePolynomialPullback g.left)
  (nativePolynomialPullback (g.left ≫ f.left)) (nativePullbackPair f.left g.left) F G H K

/-- For Theorem 8.6 the bounded identifications and their action
on the four kinds of marks in Definition 8.5 give an actual
comparison in the full marked groupoid at the last base. -/
def readingPair
    (i : F ⋙ nativePolynomialPullback f.left ≅ G)
    (j : G ⋙ nativePolynomialPullback g.left ≅ H)
    (l : F ⋙ nativePolynomialPullback (g.left ≫ f.left) ≅ K)
    (vi : ∀ v : S.Vertex, ∃ h, i.app ((Quotient.functor S.NamedRelation).obj v) = eqToIso h)
    (vj : ∀ v : S.Vertex, ∃ h, j.app ((Quotient.functor S.NamedRelation).obj v) = eqToIso h)
    (vl : ∀ v : S.Vertex, ∃ h, l.app ((Quotient.functor S.NamedRelation).obj v) = eqToIso h)
    (hi : ∀ (n : ℕ) (v : S.Vertex) (p : ((pA).names n v).obj D.1),
      map (Marked.freeModuleSheaf U.left n) (i.hom.app ((Quotient.functor S.NamedRelation).obj v))
        (pullbackPoint f.left n ((pA).pin D n v p)) = (pB).pin D n v p)
    (hj : ∀ (n : ℕ) (v : S.Vertex) (p : ((pB).names n v).obj D.1),
      map (Marked.freeModuleSheaf V.left n) (j.hom.app ((Quotient.functor S.NamedRelation).obj v))
        (pullbackPoint g.left n ((pB).pin D n v p)) = (pC).pin D n v p)
    (hl : ∀ (n : ℕ) (v : S.Vertex) (p : ((pA).names n v).obj D.1),
      map (Marked.freeModuleSheaf V.left n) (l.hom.app ((Quotient.functor S.NamedRelation).obj v))
        (pullbackPoint (g.left ≫ f.left) n ((pA).pin D n v p)) = (pE).pin D n v p) :=
  readingMarkedArrow J A C E D (two i j l)
    (fun v => pairRoute_base f.left g.left F G H K i j l
      ((Quotient.functor S.NamedRelation).obj v) (vi v) (vj v) (vl v))
    (fun n v p => pairRoute_pin f.left g.left F G H K i j l
      ((Quotient.functor S.NamedRelation).obj v) n
      ((pA).pin D n v p) ((pB).pin D n v p) ((pC).pin D n v p) ((pE).pin D n v p)
      (hi n v p) (hj n v p) (hl n v p))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
