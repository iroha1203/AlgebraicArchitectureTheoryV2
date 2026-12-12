import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePairRoute
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIdentifiedVertexBase
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIdentifiedColumn

/-! # Theories and marked columns on the execution compositor

## Implementation notes

Use the pointwise formula for the execution comparison before
projecting to any of the fixed names.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

variable {D : Type*} [Category D] {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (F : D ⥤ TotalCategory (sheafPolynomialDiagramSemantics X))
    (G : D ⥤ TotalCategory (sheafPolynomialDiagramSemantics Y))
    (H K : D ⥤ TotalCategory (sheafPolynomialDiagramSemantics Z))
    (i : F ⋙ nativePolynomialPullback f ≅ G)
    (j : G ⋙ nativePolynomialPullback g ≅ H)
    (k : F ⋙ nativePolynomialPullback (g ≫ f) ≅ K)

/-- Theorem 8.6 compares the same theory at every vertex where
the three identifications are the given bounded transports. -/
theorem pairRoute_base (v : D) (hi : ∃ p, i.app v = eqToIso p)
    (hj : ∃ p, j.app v = eqToIso p) (hk : ∃ p, k.app v = eqToIso p) :
    ∃ p, ((pairRoute (nativePolynomialPullback f) (nativePolynomialPullback g)
      (nativePolynomialPullback (g ≫ f)) (nativePullbackPair f g) F G H K i j k).hom.app v).base = eqToHom p := by
  rw [pairRoute_hom]
  unfold pairAt
  exact identifiedPair_base f g (A := F.obj v) (B := G.obj v) (C := H.obj v) (D := K.obj v)
    (i.app v) (j.app v) (k.app v) hi hj hk

/-- Along the coefficient compositor of Theorem 8.6, a column
transported twice is the direct transport of the same original pin. -/
theorem pairRoute_pin (v : D) (n : ℕ)
    (p : Points (Marked.freeModuleSheaf X n) (F.obj v))
    (r : Points (Marked.freeModuleSheaf Y n) (G.obj v))
    (s : Points (Marked.freeModuleSheaf Z n) (H.obj v))
    (t : Points (Marked.freeModuleSheaf Z n) (K.obj v))
    (hi : map (Marked.freeModuleSheaf Y n) ((i.app v).hom) (pullbackPoint f n p) = r)
    (hj : map (Marked.freeModuleSheaf Z n) ((j.app v).hom) (pullbackPoint g n r) = s)
    (hk : map (Marked.freeModuleSheaf Z n) ((k.app v).hom) (pullbackPoint (g ≫ f) n p) = t) :
    map (Marked.freeModuleSheaf Z n) ((pairRoute (nativePolynomialPullback f) (nativePolynomialPullback g)
      (nativePolynomialPullback (g ≫ f)) (nativePullbackPair f g) F G H K i j k).hom.app v) s = t := by
  rw [pairRoute_hom]
  have result := identifiedPoint_pair (n := n) f g (A := F.obj v) (B := G.obj v) (C := H.obj v) (D := K.obj v)
    (i.app v) (j.app v) (k.app v) p r s t hi hj hk
  exact result

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
