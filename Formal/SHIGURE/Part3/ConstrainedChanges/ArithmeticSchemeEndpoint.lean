import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSchemeReadAt
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSchemeReadEq

/-! # The original endpoint with arithmetic Laws of Construction 8.8

## Implementation notes

The original vertex tests are an object property. Lift each comparison
through the fully faithful readout so that the chosen isomorphism is
retained literally, without choosing an isomorphic representative. -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

local notation "P₀" => (fun i => compile (L i))
local notation "T₀" => index L T
local notation "G" => indexedSemanticGroupoid (R := S) P Q same T
local notation "G₀" => indexedSemanticGroupoid (R := S) P₀ Q same T₀
local notation "F" => (ObjectProperty.ι (indexedModels (R := S) L T) ⋙
  FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
local notation "F₀" => FinitePolynomialConditional.endpoint (R := S) P₀ Q same T₀ edge side

/-- Reading an indexed model leaves the actual endpoint functor unchanged. -/
theorem readEndpoint_eq :
    letI := G
    letI := G₀
    (indexedEquivalence (R := S) L T).functor ⋙ F = F₀ := by
  letI := G
  letI := G₀
  exact congrArg (fun R => R ⋙ side.functor _) (readEdge_eq (S := S) L T edge)

/-- The arithmetic tests at the actual vertices do not change the
original index. Packing coefficients and forgetting them are inverse. -/
theorem indexedRead_bijective :
    letI := G
    letI := G₀
    Function.Bijective (indexedEquivalence (R := S) L T).functor.obj := by
  letI := G
  letI := G₀
  let pack : (indexedModels (R := S) L T).FullSubcategory →
      IndexedSemanticDiagram P₀ (R := S) :=
    fun D => ⟨D.obj.1, (L D.obj.1).pack D.obj.2 D.property⟩
  exact Function.bijective_iff_has_inverse.mpr ⟨pack, fun _ => rfl, fun _ => rfl⟩

variable (b : ModelGroupoid (TotalCategory (polynomialTotalSemantics S)))

/-- Read an affine endpoint in the independent locus of Definition 6.1. -/
def schemeEndpoint :
    letI := G
    letI := G₀
    EndpointFiber F₀ b ≌ EndpointFiber F b :=
  letI := G
  letI := G₀
  readAtEquivalence (indexedEquivalence L T) F b (indexedRead_bijective L T)
    (readEndpoint_eq L T edge side)

/-- The same comparison is a bijection before passing to isomorphism. -/
theorem schemeEndpoint_bijective :
    letI := G
    letI := G₀
    Function.Bijective (schemeEndpoint L T edge side b).functor.obj :=
  letI := G
  letI := G₀
  readAt_bijective (indexedEquivalence L T) F b (indexedRead_bijective L T)
    (readEndpoint_eq L T edge side)

/-- API for the readout of Construction 8.8. Read the same indexed
model and identification, transporting only along the proved equality
of endpoint functors. -/
def schemeEndpoint_record :=
  letI := G
  letI := G₀
  readAt_obj (indexedEquivalence L T) F b (readEndpoint_eq L T edge side)

end SHIGURE.ConstrainedChanges.DiagramLaws
