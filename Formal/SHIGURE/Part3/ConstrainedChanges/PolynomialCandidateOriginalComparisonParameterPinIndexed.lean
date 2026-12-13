import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonPinMatrix
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonPinDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDescent

/-! # The compared parameter preserves its original vertex and sort name -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates RealizationFamilies

/-- Use equality of named positions to transport the local parameter recovery equation of Definition
8.5. -/
private theorem pullbackIndexedPin_recovers {C C' : Type*} [Category C] [Category C']
    (F : C ⥤ C') {ι : Type*} (glob : ι → C) (loc : ι → C')
    (e : ∀ t, F.obj (glob t) ≅ loc t)
    {U : C} {U' : C'} (frame : U' ⟶ F.obj U) {s t : ι} (h : s = t)
    (x : U ⟶ glob t) (y : U' ⟶ loc t) (read : frame ≫ F.map x ≫ (e t).hom = y) :
    frame ≫ F.map (x ≫ eqToHom (congrArg glob h.symm)) ≫ (e s).hom =
      y ≫ eqToHom (congrArg loc h.symm) := by
  cases h
  simpa only [eqToHom_refl, Category.comp_id] using read

/-- The original source parameter's sort is read at the prescribed
target vertex using the same interpretation. -/
abbrev comparedParameterPosition {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    (sourceParameter : P.Parameter) (targetVertex : Q.shape.Vertex)
    (a : Interpretation (P.theory (P.parameterVertex sourceParameter)) (Q.theory targetVertex)) :
    Σ v : Q.shape.Vertex, (Q.signature v).SortType :=
  ⟨targetVertex, a.onSort (P.parameterSort sourceParameter)⟩

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)

/-- An original parameter has its specified vertex and its specified sort
at that vertex. -/
abbrev parameterPosition (P : PolynomialDiagramSpec k) (p : P.Parameter) :
    Σ w : P.shape.Vertex, (P.signature w).SortType :=
  ⟨P.parameterVertex p, P.parameterSort p⟩

/-- The actual descended carrier at the given named position. -/
abbrev parameterGlobalPositionCarrier (i : Σ w : Q.shape.Vertex, (Q.signature w).SortType) :=
  (E.globalModel i.1).str.carrier i.2

/-- The corresponding original local carrier on the given cover member. -/
abbrev parameterLocalPositionCarrier (r : cover.I₀)
    (i : Σ w : Q.shape.Vertex, (Q.signature w).SortType) :=
  (E.model r i.1).str.carrier i.2

section Target

variable (p' : Q.Parameter) (position : Σ w : Q.shape.Vertex, (Q.signature w).SortType)

/-- Read the original target parameter as a section of the compared
carrier along the prescribed name correspondence. -/
noncomputable def originalParameterNamedTarget (nameEq : position = parameterPosition Q p') :
    Marked.freeModuleSheaf T.left 1 ⟶ E.parameterGlobalPositionCarrier position :=
  E.originalDescendedParameter p' ≫
    eqToHom (congrArg E.parameterGlobalPositionCarrier nameEq.symm)

/-- The same target name correspondence on the original local parameter. -/
noncomputable def originalParameterNamedLocalTarget
    (nameEq : position = parameterPosition Q p') (r : cover.I₀) :
    Marked.freeModuleSheaf (cover.X r) 1 ⟶ E.parameterLocalPositionCarrier r position :=
  E.parameter p' r ≫ eqToHom (congrArg (E.parameterLocalPositionCarrier r) nameEq.symm)

/-- The same C2 module counit at a named vertex and sort. -/
private noncomputable abbrev parameterPositionCounit (r : cover.I₀)
    (i : Σ w : Q.shape.Vertex, (Q.signature w).SortType) :
    (Scheme.Modules.pullback (cover.f r)).obj (E.parameterGlobalPositionCarrier i) ≅
      E.parameterLocalPositionCarrier r i :=
  polynomialDescendedLocalCarrierIso (Q.equation i.1) (Q.rank i.1)
    (Q.degree i.1).toSheaf cover (E.vertexData i.1) r i.2

/-- The actual parameter and its named position are recovered through
the same generated C2 vertex counit on each original cover member. -/
theorem originalParameterNamedTarget_recovers
    (nameEq : position = parameterPosition Q p') (r : cover.I₀) :
    (freeModuleSheafPullbackIso (cover.f r) 1).inv ≫
      (Scheme.Modules.pullback (cover.f r)).map (E.originalParameterNamedTarget p' position nameEq) ≫
      (parameterPositionCounit E r position).hom =
    E.originalParameterNamedLocalTarget p' position nameEq r :=
  pullbackIndexedPin_recovers (Scheme.Modules.pullback (cover.f r))
    E.parameterGlobalPositionCarrier (E.parameterLocalPositionCarrier r)
    (parameterPositionCounit E r) (freeModuleSheafPullbackIso (cover.f r) 1).inv nameEq
    (E.originalDescendedParameter p') (E.parameter p' r) (E.originalDescendedParameter_recovers p' r)

end Target

variable (p : P.Parameter) (p' : Q.Parameter) (w : Q.shape.Vertex)

local notation "z" => P.parameterVertex p
local notation "s" => P.parameterSort p

/-- Parameter preservation on the actual global comparison is equivalent
to preservation of the same named local parameters by the C2 reader. -/
theorem originalNamedParameterComparison_iff_local
    (translation : Interpretation (P.theory (P.parameterVertex p)) (Q.theory w))
    (nameEq : comparedParameterPosition (P := P) (Q := Q) p w translation = parameterPosition Q p')
    (c : SheafPolynomialEndpointIso translation (D.globalModel (P.parameterVertex p)) (E.globalModel w)) :
    D.originalDescendedParameter p ≫ (c.onSort s).hom =
        E.originalParameterNamedTarget p' (comparedParameterPosition (P := P) (Q := Q) p w translation) nameEq ↔
      ∀ r : cover.I₀, D.parameter p r ≫
          ((polynomialCandidateRestrictEndpoint (P.equation z) (Q.equation w)
            (P.rank z) (Q.rank w) (P.degree z).toSheaf (Q.degree w).toSheaf cover
            (D.vertexData z) (E.vertexData w) translation c r).onSort s).hom =
        E.originalParameterNamedLocalTarget p' (comparedParameterPosition (P := P) (Q := Q) p w translation) nameEq r := by
  refine (polynomialCandidatePin_iff_local (P.equation z) (Q.equation w)
    (P.rank z) (Q.rank w) (P.degree z).toSheaf (Q.degree w).toSheaf cover
    (D.vertexData z) (E.vertexData w) translation c s 1
    (D.originalDescendedParameter p) (E.originalParameterNamedTarget p' (comparedParameterPosition (P := P) (Q := Q) p w translation) nameEq)).trans ?_
  apply forall_congr'
  intro r
  let eSrc := polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf
    cover (D.vertexData z) r s
  let eDst := polynomialDescendedLocalCarrierIso (Q.equation w) (Q.rank w) (Q.degree w).toSheaf
    cover (E.vertexData w) r (translation.onSort s)
  let H := ((polynomialCandidateRestrictEndpoint (P.equation z) (Q.equation w)
    (P.rank z) (Q.rank w) (P.degree z).toSheaf (Q.degree w).toSheaf cover
    (D.vertexData z) (E.vertexData w) translation c r).onSort s).hom
  exact originalComparisonPin_normalize (freeModuleSheafPullbackIso (cover.f r) 1) eSrc eDst
    ((Scheme.Modules.pullback (cover.f r)).map (D.originalDescendedParameter p))
    ((Scheme.Modules.pullback (cover.f r)).map (E.originalParameterNamedTarget p' (comparedParameterPosition (P := P) (Q := Q) p w translation) nameEq)) H
    (D.parameter p r) (E.originalParameterNamedLocalTarget p' (comparedParameterPosition (P := P) (Q := Q) p w translation) nameEq r)
    (D.originalDescendedParameter_recovers p r)
    (E.originalParameterNamedTarget_recovers p' (comparedParameterPosition (P := P) (Q := Q) p w translation) nameEq r)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
