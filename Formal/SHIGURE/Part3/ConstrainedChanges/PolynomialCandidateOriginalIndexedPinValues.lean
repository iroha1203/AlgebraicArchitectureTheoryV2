import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedMarkedExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSharedCarrierFrameNames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFixedPin
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonParameterPinIndexed

/-! # Actual original pin values on the indexed common execution shape -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidatePointPairwise

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {Q : FiniteDiagramPresentation.{u}} (same : P.shape = Q)
    {T : Over (Spec (.of k))} {C : FppfCover.{u,u} T.left} (D : RawPairwiseGL P T C)

/-- Use the shape equality of the indexed Definition 8.5 presentations to locate the descended
vertex of a mark. -/
private abbrev indexedVertex (v : Q.Vertex) :=
  (diagramAtShape same D).obj ((Quotient.functor Q.NamedRelation).obj v)

/-- For a Definition 8.5 mark of arity n, keep the sort and the entire map from the free module of
rank n. -/
private abbrev originalPin (n : ℕ) (v : Q.Vertex) :=
  PolynomialCandidateNativePins.Points (Marked.freeModuleSheaf T.left n) (indexedVertex same D v)

/-- The prescribed source incidence reads its original whole shared frame. -/
def sharedSourcePinValue (v : Q.Vertex) (p : SharedSourceNames P Q same v) :
    originalPin same D (rankAtShape P Q same v (sharedSourceSort P Q same v p)) v := by
  cases same
  exact ⟨sharedSourceSort P P.shape rfl v p, (D.originalSharedSourceNameFrame v p).hom⟩

/-- The prescribed target incidence reads its own interpreted carrier frame. -/
def sharedTargetPinValue (v : Q.Vertex) (p : SharedTargetNames P Q same v) :
    originalPin same D (rankAtShape P Q same v (sharedTargetSort P Q same v p)) v := by
  cases same
  exact ⟨sharedTargetSort P P.shape rfl v p, (D.originalSharedTargetNameFrame v p).hom⟩

/-- The named fixed block retains its original full mark, with the
prescribed equality of the mark's rank and its named vertex rank. -/
def fixedPinValue (v : Q.Vertex) (p : FixedNames P Q same v) :
    originalPin same D (rankAtShape P Q same v (fixedSort P Q same v p)) v := by
  cases same
  rcases p with ⟨⟨b, atVertex⟩, s⟩
  subst v
  exact ⟨(P.fixedNames b).val.onSort s,
    (RawPairwiseGL.freeRankIso T.left (P.fixedRanks b s).symm).hom ≫
      D.originalFixedComparisonPin b s⟩

/-- A retained parameter selects its actual vertex, sort and global section. -/
def parameterPinValue (v : Q.Vertex) (p : ParameterNames P Q same v) :
    originalPin same D 1 v := by
  cases same
  rcases p with ⟨p, atVertex⟩
  subst v
  exact ⟨P.parameterSort p, D.originalDescendedParameter p⟩

/-- Use the vertex theory equality to check all four kinds of Definition 8.5 marks against their
declared sorts. -/
private abbrev pinPosition (v : Q.Vertex) {n : ℕ} (pin : originalPin same D n v) :=
  cast (congrArg (fun A : PolynomialTheory => A.obj.signature.SortType)
    (diagramAtShape_vertexTheory same D v)) pin.1

/-- The native shared-source pin occupies its original declared sort. -/
theorem sharedSourcePinValue_position (v : Q.Vertex) (p : SharedSourceNames P Q same v) :
    pinPosition same D v (sharedSourcePinValue same D v p) = sharedSourceSort P Q same v p := by
  cases same
  rfl

/-- The native shared-target pin occupies its original interpreted sort. -/
theorem sharedTargetPinValue_position (v : Q.Vertex) (p : SharedTargetNames P Q same v) :
    pinPosition same D v (sharedTargetPinValue same D v p) = sharedTargetSort P Q same v p := by
  cases same
  rfl

/-- The native fixed pin occupies the sort named in its original block. -/
theorem fixedPinValue_position (v : Q.Vertex) (p : FixedNames P Q same v) :
    pinPosition same D v (fixedPinValue same D v p) = fixedSort P Q same v p := by
  cases same
  rcases p with ⟨⟨b, atVertex⟩, s⟩
  subst v
  rfl

/-- The native retained parameter keeps its original sort label. -/
theorem parameterPinValue_position (v : Q.Vertex) (p : ParameterNames P Q same v) :
    pinPosition same D v (parameterPinValue same D v p) = parameterSort P Q same v p := by
  cases same
  rcases p with ⟨p, atVertex⟩
  subst v
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
