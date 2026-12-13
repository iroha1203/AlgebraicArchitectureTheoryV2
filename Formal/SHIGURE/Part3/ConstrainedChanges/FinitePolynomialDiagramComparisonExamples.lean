import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerCandidateExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearPrimitiveBasicExamples

/-! # Shared comparison tests on the original nonlinear whole diagram

CAN-0's existing independently supplied quadratic diagram has two marked
inverse generators, fixed data and a nonzero retained state parameter. Its
identity comparison satisfies all simultaneous conditions. A state sign map
is rejected by the original quadratic quantity before any word quotient is
formed. No new fixture model or weakened Law is introduced.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.FinitePolynomialDiagramComparisonExamples

open CategoryTheory MvPolynomial PolynomialRealizations SemanticChanges.CompletionCandidates
open GeneralQuadraticExamples ActualModelExamples

/-- The original whole quadratic diagram has its simultaneous native
identity comparison, retaining both occurrences of its single vertex. -/
def quadraticComparison : WholeDiagramComparison quadraticSemantic quadraticSemantic :=
  WholeDiagramComparison.refl quadraticSemantic

/-- The same vertex comparison is used in the marked forward generator square. -/
theorem quadraticComparison_forward (S : Type) [CommRing S] [Algebra ℤ S]
    (s : SortName) (x : Fin 1 → S) :
    (quadraticSemantic.edge homEdge).val.app S s
      ((quadraticComparison.vertexIso ()).hom.app S s x) =
    (quadraticComparison.vertexIso ()).hom.app S s
      ((quadraticSemantic.edge homEdge).val.app S s x) :=
  quadraticComparison.square homEdge S s x

/-- The original retained nonzero parameter is preserved by that same vertex map. -/
theorem quadraticComparison_parameter (S : Type) [CommRing S] [Algebra ℤ S] :
    (quadraticComparison.vertexIso ()).hom.app S SortName.state (fun _ => 1) =
      (fun _ => 1) := by
  have h := quadraticComparison.parameter () S
  change (quadraticComparison.vertexIso ()).hom.app S SortName.state
    (fun _ => algebraMap ℤ S 1) = (fun _ => algebraMap ℤ S 1) at h
  simpa only [map_one] using h

/-- The original x² quantity prevents a sign map from being a model
self-comparison. This tests the primitive condition on an actual algebra. -/
theorem quadraticComparison_not_state_sign
    (a : WholeDiagramComparison quadraticSemantic quadraticSemantic) :
    (a.vertexIso ()).hom.app ℤ SortName.state (fun _ => 1) (0 : Fin 1) ≠ -1 := by
  intro sign
  have h := congrFun ((a.vertexIso ()).quantity_comm ℤ ()
    (Assignment.cons (fun _ => 1) Assignment.empty)) (0 : Fin 1)
  change (a.vertexIso ()).hom.app ℤ SortName.state (fun _ => 1) (0 : Fin 1) =
    ((a.vertexIso ()).hom.app ℤ SortName.state (fun _ => 1) (0 : Fin 1)) ^ 2 at h
  rw [sign] at h
  norm_num at h

/-- The inverse-family GL extraction recovers the whole native forward
comparison on every algebra, including its original quadratic model. -/
theorem quadraticComparison_GL_recovery
    (a : WholeDiagramComparison quadraticSemantic quadraticSemantic)
    (S : Type) [CommRing S] [Algebra ℤ S] (s : SortName) (x : Fin 1 → S) :
    (a.matrices ()).natural.app S s x = (a.vertexIso ()).hom.app S s x :=
  congrArg (fun H : NaturalLinearStateFamily ℤ id (fun _ : SortName => 1)
    (fun _ => 1) => H.app S s x) (a.matrices_natural ())

/-- Remove only the optional fixed blocks. The original nonempty Law,
shared fixed sorts, marked inverse edges and extra/unit locus are retained. -/
def sharedOnlySpec : PolynomialDiagramSpec ℤ := {
  quadraticSpec with
  FixedBlock := Empty
  fixedBlockFinite := inferInstance
  fixedVertex f := nomatch f
  fixedSignature f := nomatch f
  fixedNames f := nomatch f
  fixedRank f := nomatch f
  fixedRanks f := nomatch f
  fixedData f := nomatch f }

/-- The original lawful quadratic model or any bounded conjugate supplies
a complete diagram with identity edges and the original retained parameter. -/
def sharedOnlyNaturalData
    (A : NaturalModel ℤ ActualModelExamples.theory (fun _ => 1))
    (bounded : A.val.HasDegreeBounds BoundedPrimitiveBasicExamples.quadraticBounds) :
    NaturalDiagramData sharedOnlySpec ℤ where
  models _ := A
  bounds _ := bounded
  edge _ := ⟨identityLinearStateFamily ℤ _, identityLinearStateFamily_preserves ℤ A⟩
  shared _ := by intro S inst alg s hs x j; rfl
  parameters _ _ := 1

/-- Generic parameter readout avoids expanding any particular model's
primitive coefficients when reading an unrelated scalar position. -/
private theorem diagram_parameter_readout {P : PolynomialDiagramSpec ℤ}
    (D : NaturalDiagramData P ℤ) (p : P.Parameter)
    (j : Fin (P.rank (P.parameterVertex p) (P.parameterSort p))) :
    D.coordinates (.inr (.inr ⟨p, j⟩)) = D.parameters p j := rfl

/-- Scalar polynomial evaluation is proved before substituting a concrete
whole diagram, keeping the large specification out of arithmetic elaboration. -/
private theorem scalar_one_equation {I : Type} (x : I → ℤ) (i : I) (h : x i = 1) :
    aeval x (X i - 1 : MvPolynomial I ℤ) = 0 := by
  rw [map_sub, aeval_X, map_one, h, sub_self]

/-- The same abstract scalar readout supplies the original unit condition. -/
private theorem scalar_one_unit {I : Type} (x : I → ℤ) (i : I) (h : x i = 1) :
    IsUnit (aeval x (X i : MvPolynomial I ℤ)) := by
  rw [aeval_X, h]
  exact isUnit_one

/-- The retained original state parameter has its own full coordinate. -/
private def sharedOnlyParameterCoordinate : sharedOnlySpec.Coordinate :=
  .inr (.inr ⟨(), (0 : Fin 1)⟩)

/-- The original extra polynomial, with its coefficient ring fully specified. -/
private theorem sharedOnly_extraEquation (i : sharedOnlySpec.EquationName) :
    sharedOnlySpec.extraEquation i =
      (X sharedOnlyParameterCoordinate : MvPolynomial sharedOnlySpec.Coordinate ℤ) - 1 := rfl

/-- The original unit polynomial uses the same retained scalar coordinate. -/
private theorem sharedOnly_unitValue (i : sharedOnlySpec.UnitName) :
    sharedOnlySpec.unitValue i =
      (X sharedOnlyParameterCoordinate : MvPolynomial sharedOnlySpec.Coordinate ℤ) := rfl

/-- The actual scalar value is read independently of the full vertex model. -/
private theorem sharedOnly_parameter_coordinate
    (A : NaturalModel ℤ ActualModelExamples.theory (fun _ => 1))
    (bounded : A.val.HasDegreeBounds BoundedPrimitiveBasicExamples.quadraticBounds) :
    (sharedOnlyNaturalData A bounded).coordinates sharedOnlyParameterCoordinate = 1 := by
  change (sharedOnlyNaturalData A bounded).coordinates (.inr (.inr ⟨(), (0 : Fin 1)⟩)) = 1
  rw [diagram_parameter_readout]
  rfl

/-- This is an actual semantic diagram, retaining the original required
Law, path equations and nonempty extra polynomial/unit conditions. -/
def sharedOnlyDiagram
    (A : NaturalModel ℤ ActualModelExamples.theory (fun _ => 1))
    (bounded : A.val.HasDegreeBounds BoundedPrimitiveBasicExamples.quadraticBounds) :
    SemanticDiagram sharedOnlySpec ℤ where
  toNaturalDiagramData := sharedOnlyNaturalData A bounded
  relations r S _ _ s x j := by
    cases r <;> simp only [NaturalDiagramData.pathFamily, sharedOnlyNaturalData,
      sharedOnlySpec, quadraticSpec, inverseShape]
    all_goals
      dsimp only [diagramPathFamily]
      simp only [cast_eq, Fin.cast_eq_self]
      rfl
  fixed f := nomatch f
  equations i := by
    rw [sharedOnly_extraEquation]
    exact scalar_one_equation _ _ (sharedOnly_parameter_coordinate A bounded)
  units i := by
    rw [sharedOnly_unitValue]
    exact scalar_one_unit _ _ (sharedOnly_parameter_coordinate A bounded)

/-- The original parameter carrier has an actual invertible sign matrix. -/
def parameterSignMatrix : Matrix.GeneralLinearGroup (Fin 1) ℤ where
  val _ _ := -1
  inv _ _ := -1
  val_inv := by decide
  inv_val := by decide

/-- Only the original shared parameter sort changes basis. State and
observation-value carriers retain their identity bases. -/
def parameterSignBasis : PolynomialBasisFamily ℤ (fun _ : SortName => 1)
  | .parameter => parameterSignMatrix
  | .state | .value => 1

/-- The original nonlinear model is conjugated, so the primitive equations
remain genuine instead of replacing the model by a trivial structure. -/
def parameterSignModel := ActualModelExamples.model.changeBasis parameterSignBasis

/-- The original full quadratic degree chart survives this actual basis change. -/
theorem parameterSignModel_bounds : parameterSignModel.val.HasDegreeBounds
    BoundedPrimitiveBasicExamples.quadraticBounds :=
  ActualModelExamples.natural.changeBasis_hasDegreeBounds parameterSignBasis
    BoundedPrimitiveBasicExamples.quadraticBounds
      BoundedPrimitiveBasicExamples.natural_hasQuadraticBounds

/-- Source with no fixed block still has the original shared fixed-sort declaration. -/
def sharedOnlySource := sharedOnlyDiagram ActualModelExamples.model
  BoundedPrimitiveBasicExamples.natural_hasQuadraticBounds

/-- Target retains all original object conditions after conjugating the real model. -/
def sharedOnlyTarget := sharedOnlyDiagram parameterSignModel parameterSignModel_bounds

/-- This independent native isomorphism preserves every actual primitive,
including the nonempty original Law, through conjugation. -/
def parameterSignIso : NaturalLinearModelIso (sharedOnlySource.models ())
    (sharedOnlyTarget.models ()) :=
  NaturalLinearModelIso.ofBasis ActualModelExamples.model parameterSignBasis

/-- Every original edge square commutes for the same nonidentity vertex
isomorphism. Thus the missing condition cannot be inferred from edge squares. -/
theorem parameterSign_edge_square (e : sharedOnlySpec.shape.Edge)
    (S : Type) [CommRing S] [Algebra ℤ S] (s : SortName) (x : Fin 1 → S) :
    (sharedOnlyTarget.edge e).val.app S s (parameterSignIso.hom.app S s x) =
      parameterSignIso.hom.app S s ((sharedOnlySource.edge e).val.app S s x) := rfl

/-- The original retained state parameter is also preserved by the same isomorphism. -/
theorem parameterSign_retained_parameter (S : Type) [CommRing S] [Algebra ℤ S] :
    parameterSignIso.hom.app S SortName.state (fun _ => 1) = (fun _ => 1) := by
  apply PolynomialBasisFamily.natural_app_eq_self
  rfl

/-- The shared parameter component of the genuine primitive-preserving
isomorphism is nonidentity on the actual integer carrier. -/
theorem parameterSign_parameter_nonidentity :
    parameterSignIso.hom.app ℤ SortName.parameter (fun _ => 1) (0 : Fin 1) ≠ 1 := by
  change parameterSignBasis⁻¹.natural.app ℤ SortName.parameter (fun _ => 1) (0 : Fin 1) ≠ 1
  rw [PolynomialBasisFamily.natural_app (sig := ActualModelExamples.signature)
    (parameterSignBasis⁻¹)]
  norm_num [parameterSignBasis, parameterSignMatrix]

/-- With no fixed blocks, the original shared-sort declaration independently
rejects this nonidentity GL, despite actual primitive, edge and parameter preservation. -/
theorem sharedOnly_rejects_parameterSign :
    ¬ ∃ a : WholeDiagramComparison sharedOnlySource sharedOnlyTarget,
      a.vertexIso () = parameterSignIso := by
  rintro ⟨a, same⟩
  have member : SortName.parameter ∈ sharedOnlySpec.sharedSorts homEdge := by
    change SortName.parameter ∈ MovingPrimitiveBasicExamples.fixedData.fixedSorts
    exact ⟨false, rfl⟩
  have fixed := a.shared_source homEdge SortName.parameter member ℤ (fun _ => 1)
  change (a.vertexIso ()).hom.app ℤ SortName.parameter (fun _ => 1) = (fun _ => 1) at fixed
  rw [same] at fixed
  exact parameterSign_parameter_nonidentity (congrFun fixed (0 : Fin 1))

end SHIGURE.ConstrainedChanges.FinitePolynomialDiagramComparisonExamples
