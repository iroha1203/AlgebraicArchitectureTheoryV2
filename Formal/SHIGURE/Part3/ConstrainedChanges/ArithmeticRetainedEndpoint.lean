import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticRetainedRead

/-! # Reading the supported identification in the arithmetic sheaf fiber

## Implementation notes

Construction 8.8 evaluates the original identification as well as the
admitted record. Comparing the entire execution functor keeps the index
and all its arrows visible. Pointwise equivalence of the endpoint models
alone would leave the action on their comparisons unspecified.
-/

universe u v w
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram PolynomialCandidateIndexedExecution
open PolynomialSupportedTerminals

/-- Compose the equalities on admitted records and on whole executions
before evaluating a vertex, as required in Corollary 8.9. -/
private theorem composeRead {A B C D X Y : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* X] [Category* Y]
    (e : A ⥤ B) (i : A ⥤ C) (j : B ⥤ D) (m : C ⥤ D) (f : C ⥤ X) (g : D ⥤ X)
    (v : X ⥤ Y) (h : e ⋙ j = i ⋙ m) (q : m ⋙ g = f) :
    i ⋙ f ⋙ v = e ⋙ j ⋙ g ⋙ v := by
  rw [← q]
  exact congrArg (fun t : A ⥤ D => t ⋙ g ⋙ v) h.symm

/-- Construction 8.8 on a fixed realization is invariant under replacing
the endpoint leg by a proved equality of functors. -/
private def readOver {A B X : Type*} [Groupoid.{v} A] [Groupoid.{w} B] [Category* X]
    (e : A ≌ B) (f : A ⥤ X) (g : B ⥤ X) (h : f = e.functor ⋙ g) (a : X) :
    EndpointFiber f a ⥤ EndpointFiber g a := by
  subst f
  exact candidateEndpointComparison e g a

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
  (L : ∀ i, DiagramLaws (P i)) (J : OriginalDiagramIndex P S same)
  (d : ∀ i, OriginalExtraCoordinates (P i) T)
  (edge : S.Edge) (side : EndpointChoice)

local notation "J₀" => index L J
local notation "decl" => fun i => labels (L i) (d i)
local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid J₀ T
local notation "v₀" => markedIndexedEndpointVertex edge side
local notation "D₀" => TotalCategory (sheafPolynomialDiagramSemantics T.left)
local notation "edgeMap" => gatedIndependentIndexedEdge J T (sheafLocus L J d) edge

/-- Either end of the selected edge in Construction 8.8 is read on
the original path quotient, with its entire action on comparisons. -/
private theorem sheafEndpoint_read :
    letI := G
    let w := (Quotient.functor S.NamedRelation).obj v₀
    edgeMap ⋙ side.functor _ = (sheafLocus L J d).ι ⋙ originalRead J ⋙
      CategoryTheory.Prod.snd I (Core (S.Execution ⥤ D₀)) ⋙ ((CategoryTheory.evaluation S.Execution D₀).obj w).core := by
  letI := G
  cases side <;> rfl

/-- The endpoint on the compiled locus is the actual independent
endpoint after reading the arithmetic sheaf diagram of Theorem 8.6. -/
theorem arithmeticEndpoint_eq :
    letI := G
    letI := H
    originalEndpointAt J₀ decl v₀ =
      (markedSheafEquivalence L J d).functor ⋙ edgeMap ⋙ side.functor _ := by
  letI := G
  letI := H
  rw [sheafEndpoint_read]
  let w := (Quotient.functor S.NamedRelation).obj v₀
  exact composeRead (markedSheafEquivalence L J d).functor
    (markedAtlasLocus J₀ decl).ι (sheafLocus L J d).ι (readMarked L J)
    (originalRead J₀) (originalRead J)
    (CategoryTheory.Prod.snd I (Core (S.Execution ⥤ D₀)) ⋙ ((CategoryTheory.evaluation S.Execution D₀).obj w).core)
    (retainedLocusRead L J d) (retainedExecution (T := T) L J)

/-- Pull an identification-dependent evaluation back to the source
fiber of the retained word comparison of Corollary 8.9. -/
def readArithmeticEndpoint (a : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics T.left))) :
    letI := G
    letI := H
    EndpointFiber (originalEndpointAt J₀ decl v₀) a ⥤ RecordEndpointFiber edgeMap side a := by
  letI := G
  letI := H
  exact readOver (markedSheafEquivalence L J d) (originalEndpointAt J₀ decl v₀)
    (edgeMap ⋙ side.functor _) (arithmeticEndpoint_eq L J d edge side) a

end SHIGURE.ConstrainedChanges.DiagramLaws
