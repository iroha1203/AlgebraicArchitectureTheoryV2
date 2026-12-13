import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalEndpointAt

/-! # A supported translation for the external identification

## Implementation notes

The external endpoint need not be an admitted marked record.
Keep its representative on the object only. Every comparison of
the original fixed fiber remains available between such objects.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open PolynomialCandidateIndexedExecution PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} {P : I → PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))}
  [Groupoid.{u} I] {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
  (J : OriginalDiagramIndex P S same) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

open RealizationFamilies

local notation "G" => independentLawfulGroupoid J T
local notation "D" => TotalCategory (sheafPolynomialDiagramSemantics T.left)

variable {l : I} (Z : IndependentLawfulObjects (P := P) T l) (v : S.Vertex)
local notation "w" => CategoryTheory.Functor.obj (Quotient.functor S.NamedRelation) v
local notation "vZ" => independentDiagramAtShape_vertexTheory (same l) Z.val Z.property v
local notation "F" => originalEndpointAt J decl v

/-- A fixed realization at one vertex for the restriction
of the external identification in Construction 8.8. -/
def vertexRealization :
    ModelGroupoid D :=
  ⟨(independentDiagramAtShape (same l) Z.val Z.property).obj w⟩

local notation "a" => vertexRealization (same := same) Z v

/-- Corollary 8.9. Mark the theory representative used to restrict
the external identification, keeping the entire original Hom sets. -/
abbrev SupportedVertexEndpoint :=
  letI := G
  InducedCategory (EndpointFiber F a)
    (fun x : (Σ x : EndpointFiber F a,
      {φ : x.fst.obj.1 ⟶ l //
        x.iso.hom.iso.hom.base ≫ eqToHom vZ =
          eqToHom (independentDiagramAtShape_vertexTheory (same x.fst.obj.1)
            x.fst.obj.2.val x.fst.obj.2.property v) ≫ J.theory.map φ v}) => x.1)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
