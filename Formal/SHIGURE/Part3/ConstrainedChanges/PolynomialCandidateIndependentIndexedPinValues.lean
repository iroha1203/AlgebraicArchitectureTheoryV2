import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinFunctor

/-! # Original named pins of each independently specified marked object -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open PolynomialCandidateNativePins

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {S : FiniteDiagramPresentation.{u}} (same : P.shape = S)
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (law : A.OriginalRelations)

/-- Use the relation proof to type a rank-labelled map at the quotient vertex of the aligned diagram
in Definition 8.5. -/
private abbrev originalPin (n : ℕ) (v : S.Vertex) :=
  Points (Marked.freeModuleSheaf T.left n)
    ((independentDiagramAtShape same A law).obj ((Quotient.functor S.NamedRelation).obj v))

/-- The original source incidence uses the actual given shared frame. -/
def independentSharedSourcePin (v : S.Vertex) (p : SharedSourceNames P S same v) :
    originalPin same A law (rankAtShape P S same v (sharedSourceSort P S same v p)) v := by
  cases same
  let s := sharedSourceSort P P.shape rfl v p
  exact ⟨s, (A.sharedFrame v s (Or.inl ⟨p, rfl⟩)).hom⟩

/-- The original target incidence uses its actual interpreted shared sort. -/
def independentSharedTargetPin (v : S.Vertex) (p : SharedTargetNames P S same v) :
    originalPin same A law (rankAtShape P S same v (sharedTargetSort P S same v p)) v := by
  cases same
  let s := sharedTargetSort P P.shape rfl v p
  exact ⟨s, (A.sharedFrame v s (Or.inr ⟨p, rfl⟩)).hom⟩

/-- A fixed name reads all columns of that separately specified original
fixed identification in its prescribed source frame. -/
def independentFixedPin (v : S.Vertex) (p : FixedNames P S same v) :
    originalPin same A law (rankAtShape P S same v (fixedSort P S same v p)) v := by
  cases same
  rcases p with ⟨⟨b, atVertex⟩, s⟩
  subst v
  exact ⟨(P.fixedNames b).val.onSort s,
    (freeRankIso T.left (P.fixedRanks b s).symm).hom ≫
      (originalFixedFrame (P := P) (T := T) b s).hom ≫ ((A.fixedMark b).onSort s).hom⟩

/-- A retained parameter reads the actual independently specified section. -/
def independentParameterPin (v : S.Vertex) (p : ParameterNames P S same v) :
    originalPin same A law 1 v := by
  cases same
  rcases p with ⟨p, atVertex⟩
  subst v
  exact ⟨P.parameterSort p, A.parameter p⟩

/-- Transport the pin's sort along the vertex theory equality to check the declared positions of
Definition 8.5. -/
private abbrev pinPosition (v : S.Vertex) {n : ℕ} (p : originalPin same A law n v) :=
  cast (congrArg (fun U : PolynomialTheory => U.obj.signature.SortType)
    (independentDiagramAtShape_vertexTheory same A law v)) p.1

/-- The given shared-source pin has its incidence sort at the indexed vertex. -/
theorem independentSharedSourcePin_position (v : S.Vertex) (p : SharedSourceNames P S same v) :
    pinPosition same A law v (independentSharedSourcePin same A law v p) = sharedSourceSort P S same v p := by
  cases same
  rfl

/-- The given shared-target pin has its interpreted incidence sort at the indexed vertex. -/
theorem independentSharedTargetPin_position (v : S.Vertex) (p : SharedTargetNames P S same v) :
    pinPosition same A law v (independentSharedTargetPin same A law v p) = sharedTargetSort P S same v p := by
  cases same
  rfl

/-- The given fixed pin occupies the original included sort of that fixed name. -/
theorem independentFixedPin_position (v : S.Vertex) (p : FixedNames P S same v) :
    pinPosition same A law v (independentFixedPin same A law v p) = fixedSort P S same v p := by
  cases same
  rcases p with ⟨⟨b, atVertex⟩, s⟩
  subst v
  rfl

/-- The given parameter pin occupies the declared retained sort. -/
theorem independentParameterPin_position (v : S.Vertex) (p : ParameterNames P S same v) :
    pinPosition same A law v (independentParameterPin same A law v p) = parameterSort P S same v p := by
  cases same
  rcases p with ⟨p, atVertex⟩
  subst v
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
