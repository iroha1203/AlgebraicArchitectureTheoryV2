import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedDegree
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts

/-! # Restricting a sheaf vertex in Theorem 8.6

## Implementation notes

Construction 7.5 selects whole declarations. Evaluate the named reduct on
arbitrary test schemes before restoring the selected equation theory.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))

attribute [local instance] FixedShared.emptyTheoryRelIsEmpty FixedShared.emptyTheoryPartialIsEmpty

variable {X : Scheme.{u}} {v : P.shape.Vertex}
    (A : SheafPolynomialModel X (P.theory v) (P.rank v) (P.degree v).toSheaf)

/-- Test lemma for Construction 7.5. For total operations and quantities the name interpretation
restricts the evaluated structure directly, allowing reuse of its Law evaluator. -/
theorem namedTest {K : Signature.{u}} {S : Theory.{u}}
    [IsEmpty K.Rel] [IsEmpty K.Partial] [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    (names : SignatureNames K S.signature) (B : LocallyFreePolynomialModels X S)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    (B.interpretationPullback names.toInterpretation).str.toStructure Y g =
      names.restrict (B.toModel Y g).obj := by
  change ((B.interpretationPullback names.toInterpretation).toModel Y g).obj = _
  rw [LocallyFreePolynomialModels.interpretationPullback_toModel]
  exact names.toInterpretation_pullback_obj_restrict (B.toModel Y g)

/-- Theorem 8.6, step 5. Keep the carriers and the bounded primitives
of Definition 8.5 at a vertex. Closure of the context supplies the
entire body of each retained equation on every test scheme. -/
def selectedSheafVertex :
    SheafPolynomialModel X (equationTheory (selectedEquation (U v))) (P.rank v ∘ Subtype.val)
      ((P.degree v).restrict (Selected.names (U v))).toSheaf where
  str := ((LocallyFreePolynomialModels.ofBounded A).interpretationPullback
    ((Selected.names (U v)).toInterpretation (T := P.theory v))).str
  carrierRank s := A.carrierRank s.val
  bounded := namedDegree (T := P.theory v) (Selected.names (U v)) (LocallyFreePolynomialModels.ofBounded A)
    (P.degree v) A.bounded
  holds Y g l := by
    change (selectedEquation (U v) l).toLaw.Holds _
    rw [selectedEquation_toLaw, namedTest]
    exact (selectedNames_law_iff (Q := diagramPresentation P v) (U := U v) (A.toModel Y g).obj
      ((P.equation v l.val.val).toLaw) (Declaration.lawBody_subset_of_mem l.val.property)).2
      (A.holds Y g l.val.val)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
