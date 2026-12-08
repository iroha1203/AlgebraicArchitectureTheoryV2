import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGlobalPointVertexModels

/-! # Normalize the original parameter with the same actual vertex counit -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open RealizationFamilies

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (p : P.Parameter)

local notation "w" => P.parameterVertex p
local notation "s" => P.parameterSort p
local notation "M" => Marked.freeModuleSheaf T.left 1
/-- The actual global carrier at the named parameter's vertex and sort. -/
abbrev descendedParameterCarrier (p : P.Parameter) : T.left.Modules :=
  (polynomialDescendedModel (P.equation (P.parameterVertex p)) (P.rank (P.parameterVertex p))
    (P.degree (P.parameterVertex p)).toSheaf cover
    (D.vertexData (P.parameterVertex p))).str.carrier (P.parameterSort p)

local notation "N" => descendedParameterCarrier D p

/-- The generated vertex carrier counit at the retained parameter sort. -/
abbrev parameterVertexCounit (r : cover.I₀) :
    (Scheme.Modules.pullback (cover.f r)).obj N ≅ (D.model r w).str.carrier s :=
  polynomialDescendedLocalCarrierIso (P.equation w) (P.rank w) (P.degree w).toSheaf cover
    (D.vertexData w) r s

/-- The original local parameter with source and target in the actual
pullbacks of their chosen global modules. -/
def normalizedParameter (r : cover.I₀) :
    (Scheme.Modules.pullback (cover.f r)).obj M ⟶ (Scheme.Modules.pullback (cover.f r)).obj N :=
  (freeModuleSheafPullbackIso (cover.f r) 1).hom ≫ D.parameter p r ≫
    (parameterVertexCounit D p r).inv

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
