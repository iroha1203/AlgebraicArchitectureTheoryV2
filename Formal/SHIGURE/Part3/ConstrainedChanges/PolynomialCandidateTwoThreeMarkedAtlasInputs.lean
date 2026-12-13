import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeAffineAtlasCover
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedNativeAtlasCore
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExampleDiagram

/-! # Independently framed nonlinear input on the original D(2) and D(3) -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise.RawPairwiseGL PolynomialCandidateComparisonFrames
open ActualModelExamples SheafPolynomialQuadraticExamples SheafPolynomialTwoThreeDescentExamples
open AtlasExample (charts charts_cover_eq)

/-- Reuse the two fixed names, their ranks and the quadratic degree bounds for the Definition 8.5
marked atlas. -/
private abbrev fixedSpec := FixedOverlapExample.spec

/-- Use a single loop with no relations to compare shared frames and retained sections in the
Definition 8.5 atlas. -/
private def shape : FiniteDiagramPresentation.{0} where
  Vertex := Unit
  quiver := ⟨fun _ _ => Unit⟩
  vertexFinite := inferInstanceAs (Finite Unit)
  generatorFinite := inferInstanceAs (Finite (Σ _ : Unit, Σ _ : Unit, Unit))
  RelationName := Empty
  relationFinite := inferInstanceAs (Finite Empty)
  source i := nomatch i
  target i := nomatch i
  left i := nomatch i
  right i := nomatch i

/-- One original nonlinear vertex with an identity generator, a shared
parameter carrier, two distinct proper fixed names and one retained section. -/
abbrev spec : PolynomialDiagramSpec ℤ where
  shape := shape
  signature _ := signature
  sortFinite _ := fixedSpec.sortFinite ()
  totalFinite _ := fixedSpec.totalFinite ()
  quantityFinite _ := fixedSpec.quantityFinite ()
  relationEmpty _ := inferInstance
  partialEmpty _ := inferInstance
  LawName _ := Unit
  lawFinite _ := inferInstanceAs (Finite Unit)
  equation _ := actualEquations
  rank _ _ := 1
  degree _ := fixedSpec.degree ()
  interpretation _ := Interpretation.identity theory
  relationTyping i := nomatch i
  sharedSorts _ := {SortName.parameter}
  sharedRanks _ _ _ := rfl
  FixedBlock := FixedOverlapExample.FixedName
  fixedBlockFinite := inferInstance
  fixedVertex _ := ()
  fixedSignature := fixedSpec.fixedSignature
  fixedNames := fixedSpec.fixedNames
  fixedRank := fixedSpec.fixedRank
  fixedRanks := fixedSpec.fixedRanks
  fixedData := fixedSpec.fixedData
  InverseName := Empty
  inverseFinite := inferInstanceAs (Finite Empty)
  inverseMark i := nomatch i
  Parameter := Unit
  parameterFinite := inferInstanceAs (Finite Unit)
  parameterVertex _ := ()
  parameterSort _ := SortName.state
  EquationName := Empty
  equationFinite := inferInstanceAs (Finite Empty)
  UnitName := Empty
  unitFinite := inferInstanceAs (Finite Empty)
  extraEquation i := nomatch i
  unitValue i := nomatch i

/-- This is the original integral base of both actual localizations. -/
abbrev integral : Over (Spec (.of ℤ)) := FixedOverlapExample.integral

/-- Keep the same canonical C2 vertex in all input variants. Its original
nonlinear operation and quantity Law are supplied before choosing frames. -/
noncomputable def native : PolynomialCandidateLocalDiagram spec localCover where
  vertex _ := canonicalData
  edge _ r := (SheafPolynomialHom.id (canonicalData.obj r)).toIdentityChange

/-- Pull the integral frame to each localization as the reference for the Proposition 7.9 sign
changes. -/
private noncomputable abbrev originalFrame (r : Fin 2) (s : SortName) :=
  pullFreeFrame (localMap r) (FixedOverlapExample.baseFrame s)

/-- Choose the state frame with the opposite sign on D(3). The separate
shared-frame perturbation changes only the parameter frame on D(3). -/
noncomputable def frame (badShared : Bool) (r : Fin 2) (s : SortName) :
    Marked.freeModuleSheaf (localCover.X r) 1 ≅ (canonicalData.obj r).str.carrier s :=
  if r = 1 ∧ (s = .state ∨ (badShared = true ∧ s = .parameter)) then
    negativeIdentityIso _ ≪≫ originalFrame r s
  else originalFrame r s

/-- Start with the same nonzero original state section everywhere, or
replace only the retained section on D(2) by zero. -/
noncomputable def retained (badParameter : Bool) (r : Fin 2) :
    Marked.freeModuleSheaf (localCover.X r) 1 ⟶ (canonicalData.obj r).str.carrier .state :=
  if badParameter = true ∧ r = 0 then 0 else (originalFrame r .state).hom

/-- The independent native local data precede the scalar arrays. Changing
one mark does not replace the original modules or their transitions. -/
noncomputable def framedOnCover (badShared badParameter : Bool) : FramedNativeAtlas spec localCover where
  native := native
  frame r _ s := frame badShared r s
  param r _ := retained badParameter r
  relation _ i := nomatch i

/-- Keep the actual original covering schemes and maps in the affine-ring
presentation of the marked decoder. -/
noncomputable def framedOnCharts (badShared badParameter : Bool) : FramedNativeAtlas spec (affineAtlasCover charts) :=
  charts_cover_eq.symm ▸ framedOnCover badShared badParameter

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
