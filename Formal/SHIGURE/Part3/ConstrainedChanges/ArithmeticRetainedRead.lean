import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSheafRestriction
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSupportedVertexEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointSupportedComparisons

/-! # The original fixed realization and its supported comparisons

## Implementation notes

The exterior diagram in Construction 8.8 supplies the fixed realization.
Requiring it to satisfy the extra coefficient equations would impose a
new admission test. The original path relations are sufficient. Equalities
of functors identify both the objects and all comparison arrows before
passing to the endpoint fibers of Corollary 8.9.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram PolynomialCandidateIndexedExecution
open PolynomialSupportedTerminals

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
  (L : ∀ i, DiagramLaws (P i)) (J : OriginalDiagramIndex P S same)
  (d : ∀ i, OriginalExtraCoordinates (P i) T)
  {U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v)}
  (A : IndexedContextInput P S same J U)
  {l : I} (Z : IndependentLawfulObjects (P := P) T l)

local notation "J₀" => index L J
local notation "decl" => fun i => labels (L i) (d i)
local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid J₀ T

/-- Compilation for Definition 6.1 changes neither the supported trees
of the original quotient comparisons nor their declaration contexts. -/
theorem endpointSupport_iff (i : I) (v : S.Vertex) :
    IndexedEndpointQuotientSupport (fun j => (L j).compile) S same J₀ U (contextInput L A) i v ↔
      IndexedEndpointQuotientSupport P S same J U A i v :=
  Iff.rfl

/-- The external diagram of Construction 8.8 retains its named path
relations without any hypothesis about admission of that diagram. -/
def markedExterior : IndependentLawfulObjects (P := fun i => (L i).compile) T l :=
  ⟨(L l).mark Z.val, Z.property⟩

omit [Groupoid I] in
/-- The prescribed realization at each vertex survives compilation
literally, so the original identification needs no transport. -/
theorem markedExterior_vertex (v : S.Vertex) :
    vertexRealization (P := fun i => (L i).compile) (same := same) (markedExterior L Z) v =
      vertexRealization (same := same) Z v :=
  rfl

/-- The translation and whole comparison read in Theorem 8.6 are
unchanged on the original independent objects before imposing Laws. -/
theorem retainedExecution :
    letI := G
    letI := H
    readMarked (T := T) L J ⋙ originalRead (T := T) J = originalRead (T := T) J₀ := by
  letI := G
  letI := H
  rfl

/-- The sheaf equivalence on admissible objects uses this same
reading on objects and all comparisons, including the fixed marks. -/
theorem retainedLocusRead :
    letI := G
    letI := H
    (markedSheafEquivalence L J d).functor ⋙ (sheafLocus L J d).ι =
      (markedAtlasLocus J₀ decl).ι ⋙ readMarked L J := by
  letI := G
  letI := H
  rfl

end SHIGURE.ConstrainedChanges.DiagramLaws
