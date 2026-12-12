import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePaths
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplex

/-! # Ordinal maps on primitive polynomial paths

## Implementation notes

The equivalence in (7.2) evaluates each primitive edge with both endpoint
identifications. Reindexing this chain also handles repeated vertices and
long edges. Defining faces and degeneracies separately on the records would
duplicate the gluing calculations. The same equivalence supplies the comparisons
`evaluatedSimplexMap_identity (primitivePathEquivalence D U data) n` and
`evaluatedSimplexMap_composition (primitivePathEquivalence D U data) θ φ`.
Using `type_of%` keeps the full edge equation without elaborating the fixed
polynomial category separately at each endpoint.
-/

noncomputable section

universe u j h
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Theorem 7.7, edge formula for `primitivePathEquivalence`. In the shared
polynomial model of Construction 7.5, the endpoint comparisons identify the
reindexed edge from `i` to `j` with the original edge from `θ i` to `θ j`,
including the identity when the two images coincide. -/
theorem primitivePathEquivalence_simplex_edge (U : NamedContext D K) (data : SharedModels X K)
    {m n : SimplexCategory} (θ : m ⟶ n)
    (path : RawArrowPaths.Paths (primitiveArrowEquiv D U data) n.len)
    (i j : Fin (m.len + 1)) (hij : i ≤ j) :
    type_of% (evaluatedSimplexMap_edge (primitivePathEquivalence D U data) θ path i j hij) :=
  evaluatedSimplexMap_edge (primitivePathEquivalence D U data) θ path i j hij

end SHIGURE.PolynomialRealizations.FixedShared
