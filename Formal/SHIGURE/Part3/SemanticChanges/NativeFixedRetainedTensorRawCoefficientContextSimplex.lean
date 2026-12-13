import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawCoefficientContext
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplexTransport

/-! # Actual ordinal operations under both proper retained Tensor transports -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))

section OneContext

variable (U : ChosenContextFamily ident)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))
  (R : CommAlgCat.{u} k) (D : TensorStructure R K)

local notation "readPaths[" Q "," data "]" =>
  retainedRawPathsEquivalence ident names (@kept) U (@trees) Q data

/-- Apply each face, degeneracy or arbitrary ordinal map on original retained raw paths. -/
def retainedRawSimplexMap {m n : SimplexCategory} (θ : m ⟶ n) :=
  evaluatedSimplexMap (readPaths[R, D]) θ

/-- The same ordinal evaluation compares every two-step reindexing. -/
def retainedRawSimplexComposition {l m n : SimplexCategory} (θ : l ⟶ m) (φ : m ⟶ n) :=
  evaluatedSimplexMap_composition (readPaths[R, D]) θ φ

/-- Both endpoint comparisons recover the originally selected long edge. -/
theorem retainedRawSimplex_edge {m n : SimplexCategory} (θ : m ⟶ n)
    (X : retainedRawPaths ident names (@kept) U (@trees) R D n.len)
    (i j : Fin (m.len + 1)) (h : i ≤ j) :
    type_of% (evaluatedSimplexMap_edge (readPaths[R, D]) θ X i j h) :=
  evaluatedSimplexMap_edge (readPaths[R, D]) θ X i j h

variable {S : CommAlgCat.{u} k} (b : R ⟶ S)

/-- Use the extended fixed structure on both sides of the ordinal naturality square for scalar
transport in Theorem 7.7. -/
private abbrev changedData := (fixedDataChange b).obj D

/-- The original retained coefficient action commutes with every raw ordinal operation. -/
def retainedRawCoefficientPaths_simplex {m n : SimplexCategory} (θ : m ⟶ n) :=
  evaluatedSimplexMap_naturality (readPaths[R, D]) (readPaths[S, (changedData R D b)])
    (totalCoefficientChange ident U names (@kept) (@trees) b D)
    (retainedRawCoefficientPaths ident names (@kept) U (@trees) R D b)
    (retainedRawCoefficientPaths_evaluation ident names (@kept) U (@trees) R D b) θ

end OneContext

section TwoContexts

variable {U V : ChosenContextFamily ident} (inside : U ≤ V)
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (V.val i)) (V.val l))
  (R : CommAlgCat.{u} k) (D : TensorStructure R K)

/-- The original supported restriction commutes with every raw ordinal operation. -/
def retainedRawContextPaths_simplex {m n : SimplexCategory} (θ : m ⟶ n) :=
  evaluatedSimplexMap_naturality
    (retainedRawPathsEquivalence ident names (@kept) V (@treesV) R D)
    (retainedRawPathsEquivalence ident names (@kept) U (@treesU) R D)
    (nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) R D)
    (retainedRawContextPaths ident names (@kept) inside (@treesU) (@treesV) R D)
    (retainedRawContextPaths_evaluation ident names (@kept) inside (@treesU) (@treesV) R D) θ

end TwoContexts
end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
