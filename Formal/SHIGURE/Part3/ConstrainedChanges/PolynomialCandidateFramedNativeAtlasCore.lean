import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitChartFromActual
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAffineAtlas
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitChartFramedReadback

/-! # Framed local native models give the actual chart cores before checking overlaps -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k) {X : Scheme.{u}}

/-- These are the original individually lawful local models, frames and
named executions. Their mixed maps need not agree on the overlap. -/
structure FramedNativeAtlas (cover : FppfCover.{u,v} X) where
  native : PolynomialCandidateLocalDiagram P cover
  frame (r : cover.I₀) (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    Marked.freeModuleSheaf (cover.X r) (P.rank z s) ≅ ((native.vertex z).obj r).str.carrier s
  param (r : cover.I₀) (p : P.Parameter) : Marked.freeModuleSheaf (cover.X r) 1 ⟶
    ((native.vertex (P.parameterVertex p)).obj r).str.carrier (P.parameterSort p)
  relation (r : cover.I₀) : P.shape.RespectsRelations (native.localPaths r)

namespace FramedNativeAtlas

variable {P} {U : X.AffineOpenCover} (D : FramedNativeAtlas P (affineAtlasCover U)) (r : U.I₀)

/-- The existing local models in the actual affine frames. -/
noncomputable abbrev model (v : P.shape.Vertex) := (D.native.vertex v).obj r

/-- The actual independently supplied mixed generators on the same models. -/
noncomputable abbrev edge (e : P.shape.Edge) := D.native.edge e r

/-- The finite shared-matrix laws before gluing any overlap. -/
abbrev Shared (r : U.I₀) :=
  ∀ e : P.shape.Edge, fixedMatrices (P.sharedSorts e) (P.sharedRanks e)
    ((PolynomialCandidateFullObject.rawData P (D.model r) (D.edge r) (D.frame r) (D.param r)).matrices e)

variable (shared : D.Shared r)

/-- Read every original bounded polynomial and mixed generator entry. -/
noncomputable def localNatural : NaturalDiagramData P (U.X r) :=
  PolynomialCandidateFullObject.naturalData P (D.model r) (D.edge r) (D.frame r) (D.param r) shared

/-- The same locally lawful native action produces each chart's own finite
relation residual without assuming any global original object or edge square. -/
noncomputable def localCore : ExplicitChartCore P (U.X r) :=
  ExplicitChartCore.ofNaturalReadout (D.localNatural r shared)
    (PolynomialCandidateFullObject.path_matrices P (D.model r) (D.edge r) (D.frame r) (D.param r) shared (D.relation r))

/-- Reconstruction of every primitive Law and all the native mixed maps
starts from precisely the same natural family read from the chart. -/
theorem localCore_natural : (D.localCore r shared).naturalData = D.localNatural r shared :=
  NaturalDiagramData.eq_of_readout_eq (D.localCore r shared).naturalData_readout

/-- The two constructions use the exact same local primitive model. -/
theorem localCore_model (z : P.shape.Vertex) :
    (D.localCore r shared).modelOn (fun v s => (D.model r v).str.carrier s) (D.frame r) z = D.model r z := by
  let realize (N : NaturalDiagramData P (U.X r)) :=
    NaturalModel.toSpecSheafOnCarriers (R := U.X r) (sig := P.signature z) (P.rank z) (P.equation z)
      (N.models z) (P.degree z) (N.bounds z) ((D.model r z).str.carrier) (D.frame r z)
  exact (congrArg realize (D.localCore_natural r shared)).trans
    (polynomialFramedModelReconstruction_eq (P.equation z) (P.rank z) (P.degree z) (D.model r z) (D.frame r z))

end FramedNativeAtlas
end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
