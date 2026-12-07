import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalPointModels
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramMatrixComparisons

/-! # Original Pi GL matrices preserve the generated local marks

The two inputs are original coordinate points of the same Pi. The comparison
contains their original GL matrices and the original all-algebra primitive,
edge, fixed and parameter equations. Its actual endpoint maps are generated
by the existing whole native/sheaf inverse. The fixed and shared identities
therefore preserve the actual marks generated from those same points.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointGL
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointLocal

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k) (x y : P.chart.Point (R := R))
  (c : WholeDiagramMatrixComparison (P.chartPointCandidateEquiv x).toSemantic
    (P.chartPointCandidateEquiv y).toSemantic)

/-- The original fixed relation vocabulary supplies the literal empty-Law
source dictionary used by the generated fixed mark. -/
local instance fixedSourceRelEmpty (f : P.FixedBlock) :
    IsEmpty (P.fixedSignature f).emptyTheory.signature.Rel :=
  show IsEmpty (P.fixedSignature f).Rel from inferInstance

/-- The original fixed partial vocabulary supplies the same empty-Law
source dictionary without a new assumption on the fixed data. -/
local instance fixedSourcePartialEmpty (f : P.FixedBlock) :
    IsEmpty (P.fixedSignature f).emptyTheory.signature.Partial :=
  show IsEmpty (P.fixedSignature f).Partial from inferInstance

/-- Each original vertex GL and its primitive equations generate an actual
lawful endpoint isomorphism between the same two realized local vertices. -/
def vertexIso (v : P.shape.Vertex) :
    SheafPolynomialEndpointIso (Interpretation.identity (P.theory v))
      (Realization.model (native P x) v) (Realization.model (native P y) v) :=
  (specFreeChartReconstructedIsoEquiv (R := R) (sig := P.signature v)
    (P.equation v) (P.rank v) (P.degree v) (P.degree v)
    ((native P x).models v) ((native P y).models v)
    ((native P x).bounds v) ((native P y).bounds v)
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s))
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s))
    (fun _ => Iso.refl _) (fun _ => Iso.refl _)).symm (c.toNative.vertexIso v)

/-- The actual endpoint uses precisely the supplied original GL family;
its primitive preservation proof does not change its carrier maps. -/
theorem vertexIso_onSort (v : P.shape.Vertex) :
    (vertexIso P x y c v).onSort =
      (specFreeChartCarrierIsoBasisEquiv (R := R) (sig := P.signature v)
        (P.rank v)
        (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s))
        (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s))
        (fun _ => Iso.refl _) (fun _ => Iso.refl _)).symm (c.matrices v) := by
  have reading := specFreeChartReconstructedIsoEquiv_symm_onSort (R := R)
    (sig := P.signature v) (P.equation v) (P.rank v) (P.degree v) (P.degree v)
    ((native P x).models v) ((native P y).models v)
    ((native P x).bounds v) ((native P y).bounds v)
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s))
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s))
    (fun _ => Iso.refl _) (fun _ => Iso.refl _) (c.toNative.vertexIso v)
  simpa only [WholeDiagramMatrixComparison.toNative,
    PolynomialBasisFamily.toNaturalIso_toBasisFamily] using reading

/-- A fixed original matrix component gives the literal identity map on the
same actual free carrier, with no new mark-preservation condition. -/
theorem vertexIso_fixed (v : P.shape.Vertex) (s : (P.signature v).SortType)
    (fixed : c.matrices v s = 1) :
    ((vertexIso P x y c v).onSort s).hom =
      𝟙 (RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s)) := by
  rw [vertexIso_onSort]
  exact specFreeChartCarrierIsoBasisEquiv_symm_component_one (R := R)
    (sig := P.signature v) (P.rank v)
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s))
    (fun _ => Iso.refl _) (c.matrices v) s fixed

/-- The original fixed-data equation forces identity on each named carrier
of the generated actual vertex endpoint. -/
theorem fixed_component (f : P.FixedBlock) (s : (P.fixedSignature f).SortType) :
    ((vertexIso P x y c (P.fixedVertex f)).onSort ((P.fixedNames f).val.onSort s)).hom =
      𝟙 (RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R))
        (P.rank (P.fixedVertex f) ((P.fixedNames f).val.onSort s))) := by
  apply vertexIso_fixed P x y c
  have fixed := (c.toNative.vertexIso (P.fixedVertex f)).toNaturalLinearStateIso.toBasisFamily_eq_one_of_app_eq
    ((P.fixedNames f).val.onSort s) (fun S _ _ z => c.fixed f S s z)
  simpa only [WholeDiagramMatrixComparison.toNative,
    PolynomialBasisFamily.toNaturalIso_toBasisFamily] using fixed

/-- The generated fixed mark uses the prescribed fixed source and the same
rank-cast frame in both local points, independently of their coefficients. -/
theorem fixedMark_carrier_same (f : P.FixedBlock) (s : (P.fixedSignature f).SortType) :
    (fixedMark P x f).onSort s = (fixedMark P y f).onSort s := by
  unfold fixedMark
  simp only [PolynomialCandidateLocalFixedMark.endpoint_carrier, Realization.frame]

/-- Every original GL comparison preserves the actual fixed mark produced
from the original point and the original P.fixedData source. -/
theorem fixedMark_square (f : P.FixedBlock) (s : (P.fixedSignature f).SortType) :
    ((fixedMark P x f).onSort s).hom ≫
        ((vertexIso P x y c (P.fixedVertex f)).onSort ((P.fixedNames f).val.onSort s)).hom =
      ((fixedMark P y f).onSort s).hom := by
  rw [fixed_component]
  let F := (FixedSource.over (algebraMap k R) (P.fixedData f)).str.carrier s
  let B := RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R))
    (P.rank (P.fixedVertex f) ((P.fixedNames f).val.onSort s))
  have identity := @Category.comp_id (Spec (.of R)).Modules
    (inferInstance : Category (Spec (.of R)).Modules) F B
    ((fixedMark P x f).onSort s).hom
  have same := congrArg (fun e : F ≅ B => e.hom) (fixedMark_carrier_same P x y f s)
  exact identity.trans same

/-- Both original shared occurrences keep their literal source frame. -/
theorem shared_source (e : P.shape.Edge) (s : (P.signature e.1).SortType)
    (hs : s ∈ P.sharedSorts e) :
    ((vertexIso P x y c e.1).onSort s).hom =
      𝟙 (RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank e.1 s)) :=
  vertexIso_fixed P x y c e.1 s (c.shared_source e s hs)

/-- The target occurrence of a shared sort is preserved as an actual
carrier map using the original interpretation's sort map. -/
theorem shared_target (e : P.shape.Edge) (s : (P.signature e.1).SortType)
    (hs : s ∈ P.sharedSorts e) :
    ((vertexIso P x y c e.2.1).onSort ((P.interpretation e).onSort s)).hom =
      𝟙 (RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R))
        (P.rank e.2.1 ((P.interpretation e).onSort s))) :=
  vertexIso_fixed P x y c e.2.1 _ (c.shared_target e s hs)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointGL
