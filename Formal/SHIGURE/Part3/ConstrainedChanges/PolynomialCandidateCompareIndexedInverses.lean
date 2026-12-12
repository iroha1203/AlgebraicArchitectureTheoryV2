import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedAtlasComparison

/-! # Inverse transport across distinct theory indices

## Implementation notes

Use a source presentation only to establish the local conditions
from its records. The comparison can change the names and number
of equations and units. The target records carry the new names.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (decl : ∀ i, OriginalExtraCoordinates (P i) T)


local notation "G" => independentLawfulGroupoid J T
local notation "Obj" => (Σ i, IndependentLawfulObjects (P := P) T i)

variable (invariance : PreservesExtraTests J decl)

/-- Theorem 8.6. The old records and the original comparison
recover the new equations and inverses on every allowed test. -/
def compareIndexedInverses :
    letI := G
    ∀ {X Y : Obj}, (X ⟶ Y) → X.2.val.FixedAtlas (decl X.1) →
      X.2.val.InverseFamily (decl X.1) → Y.2.val.InverseFamily (decl Y.1) := by
  letI := G
  intro X Y m t w
  apply X.2.val.compareInverseFamily Y.2.val (decl X.1) (decl Y.1) (invariance m)
  refine ⟨t.1, fun r => (t.2 r).val, fun r => ⟨(t.2 r).property, ?_⟩⟩
  letI : Algebra k (t.1.X r) := (extraTestScalarMap (T := T) (t.1.f r)).toAlgebra
  exact (w (t.1.X r) (t.1.f r) (t.2 r).val (t.2 r).property).conditions

local notation "act" => compareIndexedInverses J decl invariance

/-- Identity comparisons in Theorem 8.6 recover the given family. -/
theorem compareIndexedInverses_id :
    letI := G
    ∀ (X : Obj) (a : X.2.val.FixedAtlas (decl X.1)) (w : X.2.val.InverseFamily (decl X.1)),
      act (𝟙 X) a w = w := by
  letI := G
  intro X a w
  exact X.2.val.inverseFamily_unique _ _ _

/-- Theorem 8.6. All translated comparison pairs, not only
reframings over one index, obey the inverse cocycle on all tests. -/
theorem compareIndexedInverses_comp :
    letI := G
    ∀ {X Y Z : Obj} (m : X ⟶ Y) (n : Y ⟶ Z) (a : X.2.val.FixedAtlas (decl X.1))
      (b : Y.2.val.FixedAtlas (decl Y.1)) (w : X.2.val.InverseFamily (decl X.1)),
      act n b (act m a w) = act (m ≫ n) a w := by
  letI := G
  intro X Y Z m n a b w
  exact Z.2.val.inverseFamily_unique _ _ _

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
