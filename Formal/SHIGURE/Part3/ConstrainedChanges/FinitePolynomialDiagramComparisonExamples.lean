import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedContexts
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedNormalForms
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramComparisons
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

universe u
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialIndexedNativeComparisons PolynomialIndexedMatrixComparisons PolynomialIndexedBasisReindex

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The prescribed whole-rank equality transports every original labelled
vector and its inverse transport, without changing its sort label. -/
def rankPointsEquiv {σ : Type u} {m n : σ → ℕ} (same : m = n) (K : Type u) :
    (Σ s, Fin (m s) → K) ≃ (Σ s, Fin (n s) → K) := by
  cases same
  exact Equiv.refl _

/-- The established full-GL rank reindexing has its exact corresponding
whole-vector action. Only the two stated rank equalities are eliminated. -/
theorem basisPoints_normalize {σ τ : Type u} (f : σ → τ)
    {m m' : σ → ℕ} {n n' : τ → ℕ} (hm : m = m') (hn : n = n')
    (h : ∀ s, n (f s) = m s) (h' : ∀ s, n' (f s) = m' s)
    (G : PolynomialBasisFamily R m) (K : Type u) [CommRing K] [Algebra R K] :
    basisPoints f h' (reindex id (congrFun hm) G) K =
      rankPointsEquiv hn K ∘ basisPoints f h G K ∘ (rankPointsEquiv hm K).symm := by
  cases hm
  cases hn
  rfl

/-- The original labelled-vector GL action changes coefficients by the
existing mapRing on every target algebra, with the same sort/rank data. -/
theorem basisPoints_mapRing {σ τ : Type u} (f : σ → τ)
    {m : σ → ℕ} {n : τ → ℕ} (same : ∀ s, n (f s) = m s)
    (G : PolynomialBasisFamily R m) (b : R →+* S)
    (K : Type u) [CommRing K] [Algebra S K] :
    letI : Algebra R K := Algebra.compHom K b
    basisPoints f same (PolynomialBasisFamily.mapRing b G) K =
      basisPoints f same G K := by
  letI : Algebra R K := Algebra.compHom K b
  funext ⟨s,x⟩
  dsimp only [basisPoints]
  rw [PolynomialBasisFamily.mapRing_natural_app]

variable {k : Type u} [CommRing k] [Algebra k R] [Algebra k S]

/-- The literal original point chart is the invertible prescribed rank
transport, retaining all coordinates and the original sort. -/
def originalPointEquiv (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (K : Type u) (D : SemanticDiagram P R) (v : Q.Vertex) :
    (Σ s, Fin (rankAtShape P Q same v s) → K) ≃
      PolynomialIndexedPoints.Points K (totalAtShape P Q same D v) :=
  (rankPointsEquiv (modelAtShape_rank P Q same D v) K).symm

/-- This chart reads exactly the original full-vector pin construction. -/
theorem originalPointEquiv_apply (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (K : Type u) (D : SemanticDiagram P R) (v : Q.Vertex)
    (s : (theoryAtShape P Q same v).obj.signature.SortType)
    (x : Fin (rankAtShape P Q same v s) → K) :
    originalPointEquiv P Q same K D v ⟨s,x⟩ = originalPoint P Q same K D v s x := by
  cases same
  rfl

variable {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)

/-- The rank proof used by the original all-Hom GL correspondence. -/
abbrev originalRanks := original_rank_comparison (R := R)
  (P := P) (Q := Q) (same := same) (T := T.theory) T.rank_map

/-- Read every original GL at its prescribed Pi rank. This only applies the
existing rankCast/reindex to the already derived all-Hom extraction. -/
def originalBasis {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E) (v : Q.Vertex) :
    PolynomialBasisFamily R (rankAtShape (P D.1) Q (same D.1) v) :=
  reindex id (congrFun (modelAtShape_rank (P D.1) Q (same D.1) D.2 v))
    ((MatrixComparison.ofNative (ranks := originalRanks P Q same T) a).states v).matrices

/-- The same original all-Hom GL extraction acts on every original state
through its native vertex Iso and the exact prescribed rank charts. -/
theorem originalBasis_points {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E) (v : Q.Vertex)
    (K : Type u) [CommRing K] [Algebra R K] :
    basisPoints (Theory.sortMap (T.theory.map a.index v).hom) (T.rank_map a.index v)
      (originalBasis P Q same T a v) K =
      (originalPointEquiv (P E.1) Q (same E.1) K E.2 v).symm ∘
        PolynomialIndexedPoints.map K (a.vertexIso v).hom ∘
          originalPointEquiv (P D.1) Q (same D.1) K D.2 v := by
  unfold originalBasis
  rw [basisPoints_normalize
    (Theory.sortMap (T.theory.map a.index v).hom)
    (modelAtShape_rank (P D.1) Q (same D.1) D.2 v)
    (modelAtShape_rank (P E.1) Q (same E.1) E.2 v)
    (vertexRank T.theory.toTheoryIndex (T.nativeData (R := R))
      (originalRanks P Q same T) a.index v) (T.rank_map a.index v)]
  have read :
      basisPoints (Theory.sortMap (T.theory.map a.index v).hom)
        (vertexRank T.theory.toTheoryIndex (T.nativeData (R := R))
          (originalRanks P Q same T) a.index v)
        ((MatrixComparison.ofNative (ranks := originalRanks P Q same T) a).states v).matrices K =
      PolynomialIndexedPoints.map K (a.vertexIso v).hom :=
    @ofNative_states_basisPoints R ‹CommRing R› I ‹Groupoid I› Q T.theory.toTheoryIndex
      (fun i => SemanticDiagram (P i) R) (T.nativeData (R := R)) (originalRanks P Q same T)
      D E a v K ‹CommRing K› ‹Algebra R K›
  exact congrArg
    (fun f => rankPointsEquiv (modelAtShape_rank (P E.1) Q (same E.1) E.2 v) K ∘ f ∘
      (rankPointsEquiv (modelAtShape_rank (P D.1) Q (same D.1) D.2 v) K).symm) read

omit [Groupoid I] in
/-- The original coefficient vertex equality is the identity in the full
prescribed-rank chart on every target algebra. -/
theorem vertexEquality_pointEquiv (b : R →ₐ[k] S)
    (D : IndexedSemanticDiagram P (R := R)) (v : Q.Vertex)
    (K : Type u) [CommRing K] [Algebra S K]
    (p : Σ s, Fin (rankAtShape (P D.1) Q (same D.1) v s) → K) :
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    PolynomialIndexedPoints.map (R := S) K (eqToHom (vertexEquality P Q same b D v))
      (originalPointEquiv (P D.1) Q (same D.1) K (object P b D).2 v p) =
        originalPointEquiv (P D.1) Q (same D.1) K D.2 v p := by
  letI : Algebra R K := Algebra.compHom K b.toRingHom
  rcases p with ⟨s,x⟩
  rw [originalPointEquiv_apply, originalPointEquiv_apply]
  unfold object fiberObject
  exact original_vertex_point (P D.1) Q (same D.1) b D.2 K v s x

/-- Arbitrary coefficient change preserves the actual full native point
map in the original prescribed-rank charts, for every original index arrow. -/
theorem comparison_chart_points (b : R →ₐ[k] S)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E) (v : Q.Vertex)
    (K : Type u) [CommRing K] [Algebra S K] :
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    (originalPointEquiv (P E.1) Q (same E.1) K (object P b E).2 v).symm ∘
        PolynomialIndexedPoints.map (R := S) K ((comparison P Q same T b a).vertexIso v).hom ∘
        originalPointEquiv (P D.1) Q (same D.1) K (object P b D).2 v =
      (originalPointEquiv (P E.1) Q (same E.1) K E.2 v).symm ∘
        PolynomialIndexedPoints.map (R := R) K (a.vertexIso v).hom ∘
          originalPointEquiv (P D.1) Q (same D.1) K D.2 v := by
  letI : Algebra R K := Algebra.compHom K b.toRingHom
  funext p
  apply (originalPointEquiv (P E.1) Q (same E.1) K (object P b E).2 v).injective
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  apply vertexIso_point P Q same T b a K v
  rw [vertexEquality_pointEquiv, vertexEquality_pointEquiv]
  exact ((originalPointEquiv (P E.1) Q (same E.1) K E.2 v).apply_symm_apply _).symm

/-- Every full GL, including its inverse, changes coefficients by mapRing
on this same native coefficient functor. The only normalization is the
original prescribed rankCast, and no flatness premise occurs. -/
theorem originalBasis_comparison (b : R →ₐ[k] S)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E) (v : Q.Vertex) :
    originalBasis P Q same T (comparison P Q same T b a) v =
      PolynomialBasisFamily.mapRing b.toRingHom (originalBasis P Q same T a v) := by
  apply basisPoints_injective (Theory.sortMap (T.theory.map a.index v).hom) (T.rank_map a.index v)
  intro K inst alg
  letI : Algebra R K := Algebra.compHom K b.toRingHom
  rw [basisPoints_mapRing]
  have left :
      basisPoints (Theory.sortMap (T.theory.map a.index v).hom) (T.rank_map a.index v)
        (originalBasis P Q same T (comparison P Q same T b a) v) K =
      (originalPointEquiv (P E.1) Q (same E.1) K (object P b E).2 v).symm ∘
        PolynomialIndexedPoints.map (R := S) K ((comparison P Q same T b a).vertexIso v).hom ∘
          originalPointEquiv (P D.1) Q (same D.1) K (object P b D).2 v :=
    originalBasis_points (R := S) P Q same T (comparison P Q same T b a) v K
  have right :
      basisPoints (Theory.sortMap (T.theory.map a.index v).hom) (T.rank_map a.index v)
        (originalBasis P Q same T a v) K =
      (originalPointEquiv (P E.1) Q (same E.1) K E.2 v).symm ∘
        PolynomialIndexedPoints.map (R := R) K (a.vertexIso v).hom ∘
          originalPointEquiv (P D.1) Q (same D.1) K D.2 v :=
    originalBasis_points (R := R) P Q same T a v K
  exact left.trans ((comparison_chart_points P Q same T b a v K).trans right.symm)

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialIndexedNativeComparisons PolynomialIndexedMatrixComparisons PolynomialIndexedBasisReindex

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)

/-- Equality transport of whole original objects at the same original
indices introduces no GL factor in their prescribed-rank readout. -/
theorem originalBasis_eq_transport {i j : I}
    {D D' : SemanticDiagram (P i) R} {E E' : SemanticDiagram (P j) R}
    (hD : D' = D) (hE : E' = E)
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) ⟨i,D⟩ ⟨j,E⟩)
    (v : Q.Vertex) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    originalBasis P Q same T
      (eqToHom (congrArg (fun D : SemanticDiagram (P i) R =>
          (⟨i,D⟩ : IndexedSemanticDiagram P (R := R))) hD) ≫ a ≫
        eqToHom (congrArg (fun E : SemanticDiagram (P j) R =>
          (⟨j,E⟩ : IndexedSemanticDiagram P (R := R))) hE.symm)) v =
      originalBasis P Q same T a v := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  cases hD
  cases hE
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The same endpoint equality transports retain the actual specified
index arrow, in addition to all full GL entries. -/
theorem index_eq_transport {i j : I}
    {D D' : SemanticDiagram (P i) R} {E E' : SemanticDiagram (P j) R}
    (hD : D' = D) (hE : E' = E)
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) ⟨i,D⟩ ⟨j,E⟩) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    (eqToHom (congrArg (fun D : SemanticDiagram (P i) R =>
          (⟨i,D⟩ : IndexedSemanticDiagram P (R := R))) hD) ≫ a ≫
        eqToHom (congrArg (fun E : SemanticDiagram (P j) R =>
          (⟨j,E⟩ : IndexedSemanticDiagram P (R := R))) hE.symm)).index = a.index := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  cases hD
  cases hE
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialIndexedNativeComparisons PolynomialIndexedMatrixComparisons PolynomialIndexedBasisReindex
  PolynomialIndexedCoefficients

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)

/-- Read the candidate's actual original full GL data, using only its
prescribed Pi-rank normalization, before native extraction. -/
def indexedCandidateBasis :
    letI := indexedCandidateGroupoid (R := R) P Q same T
    {c d : IndexedDiagramCandidate P R} → (c ⟶ d) → (v : Q.Vertex) →
      PolynomialBasisFamily R (rankAtShape (P c.1) Q (same c.1) v) := by
  letI := indexedCandidateGroupoid (R := R) P Q same T
  intro c d a v
  exact reindex id (congrFun (modelAtShape_rank (P c.1) Q (same c.1) c.2.toSemantic v))
    (a.states v).matrices

/-- The original all-Hom inverse returns every candidate GL entry when the
same evaluation map is extracted. This is its established inverse law. -/
theorem indexedCandidateBasis_evaluation :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    ∀ {c d : IndexedDiagramCandidate P R} (a : c ⟶ d) (v : Q.Vertex),
      originalBasis P Q same T ((indexedCandidateEvaluation (R := R) P Q same T).map a) v =
        indexedCandidateBasis P Q same T a v := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  intro c d a v
  change reindex id (congrFun (modelAtShape_rank (P c.1) Q (same c.1) c.2.toSemantic v))
    ((MatrixComparison.ofNative (ranks := originalRanks P Q same T) a.toNative).states v).matrices =
    reindex id (congrFun (modelAtShape_rank (P c.1) Q (same c.1) c.2.toSemantic v)) (a.states v).matrices
  rw [MatrixComparison.ofNative_toNative]

/-- Actual coefficient evaluation components are the original literal
object equalities, rather than a newly chosen family of semantic comparisons. -/
theorem indexedCandidateCoefficientEvaluationIso_hom_app (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    ∀ c : IndexedDiagramCandidate P R,
      (indexedCandidateCoefficientEvaluationIso P Q same T b).hom.app c =
        eqToHom (indexedCoefficient_candidate_object P b c) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  intro c
  rfl

/-- A commutative naturality square determines the transported Hom at its
actual equality endpoints. The proof is ordinary equality transport. -/
private theorem coefficient_square_readout {C : Type*} [Category C]
    {X Y X' Y' : C} (p : X = Y) (q : X' = Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : f ≫ eqToHom q = eqToHom p ≫ g) :
    g = eqToHom p.symm ≫ f ≫ eqToHom q := by
  cases p
  cases q
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h.symm

/-- Every actual candidate coefficient Hom evaluates to the original
native coefficient Hom at the literal recovered candidate endpoints. -/
theorem indexedCandidateCoefficientFunctor_map_native (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    ∀ {c d : IndexedDiagramCandidate P R} (a : c ⟶ d),
      (indexedCandidateEvaluation (R := S) P Q same T).map
          ((indexedCandidateCoefficientFunctor P Q same T b).map a) =
        eqToHom (indexedCoefficient_candidate_object P b c).symm ≫
          (indexedSemanticCoefficientFunctor P Q same T b).map
            ((indexedCandidateEvaluation (R := R) P Q same T).map a) ≫
              eqToHom (indexedCoefficient_candidate_object P b d) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  intro c d a
  have h := (indexedCandidateCoefficientEvaluationIso P Q same T b).hom.naturality a
  simp only [Functor.comp_map, indexedCandidateCoefficientEvaluationIso_hom_app] at h
  exact coefficient_square_readout (indexedCoefficient_candidate_object P b c)
    (indexedCoefficient_candidate_object P b d) _ _ h

omit [Groupoid I] in
/-- The original object equality holds in the same original Pi fiber,
with its literal coefficient diagram and retained unit inverse. -/
theorem indexedCoefficient_candidate_fiber (b : R →ₐ[k] S)
    (c : IndexedDiagramCandidate P R) :
    fiberObject P b (indexedCandidateObject P c) = (c.2.mapCoefficients b).toSemantic :=
  eq_of_heq (Sigma.mk.inj (indexedCoefficient_candidate_object P b c)).2

/-- Every candidate coefficient Hom retains the original specified index
arrow, via the same native evaluation and its literal endpoint equalities. -/
theorem indexedCandidateCoefficientFunctor_map_index (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    ∀ {c d : IndexedDiagramCandidate P R} (a : c ⟶ d),
      ((indexedCandidateCoefficientFunctor P Q same T b).map a).index = a.index := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  intro c d a
  change ((indexedCandidateEvaluation (R := S) P Q same T).map
      ((indexedCandidateCoefficientFunctor P Q same T b).map a)).index =
    ((indexedCandidateEvaluation (R := R) P Q same T).map a).index
  have hmap := indexedCandidateCoefficientFunctor_map_native P Q same T b a
  have hindex := congrArg (fun f => f.index) hmap
  have endpoint := index_eq_transport (R := S) P Q same T
    (indexedCoefficient_candidate_fiber P b c).symm (indexedCoefficient_candidate_fiber P b d).symm
    ((indexedSemanticCoefficientFunctor P Q same T b).map
      ((indexedCandidateEvaluation (R := R) P Q same T).map a))
  exact hindex.trans (endpoint.trans
    (indexedSemanticCoefficientFunctor_map_index P Q same T b
      ((indexedCandidateEvaluation (R := R) P Q same T).map a)))

/-- The original whole-object equality transports keep the exact full GL.
Their supplied proofs are retained verbatim; no second Sigma equality is
reconstructed from a fiber equality in the actual coefficient application. -/
private theorem originalBasis_whole_transport {i j : I}
    {D D' : SemanticDiagram (P i) R} {E E' : SemanticDiagram (P j) R}
    (hD : (⟨i,D'⟩ : IndexedSemanticDiagram P (R := R)) = ⟨i,D⟩)
    (hE : (⟨j,E'⟩ : IndexedSemanticDiagram P (R := R)) = ⟨j,E⟩)
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) ⟨i,D⟩ ⟨j,E⟩)
    (v : Q.Vertex) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    originalBasis P Q same T (eqToHom hD ≫ a ≫ eqToHom hE.symm) v =
      originalBasis P Q same T a v := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  have fd : D' = D := eq_of_heq (Sigma.mk.inj hD).2
  have fe : E' = E := eq_of_heq (Sigma.mk.inj hE).2
  cases fd
  cases fe
  have hd : hD = rfl := Subsingleton.elim _ _
  have he : hE = rfl := Subsingleton.elim _ _
  cases hd
  cases he
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]


/-- The exact original GL readout equality between the two native Homs.
The two source fibers retain the same prescribed original index. This names
only the existing equality, with no action or preservation certificate. -/
def NativeBasisFormula {i j : I}
    {D D' : SemanticDiagram (P i) R} {E E' : SemanticDiagram (P j) R}
    (f : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) ⟨i,D'⟩ ⟨j,E'⟩)
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) ⟨i,D⟩ ⟨j,E⟩)
    (v : Q.Vertex) : Prop :=
  originalBasis P Q same T f v = originalBasis P Q same T a v

/-- Apply the already proved original transport/readout equality to an
abstract native Hom equality. Its actual coefficient equality is discharged
by the established candidate-evaluation naturality theorem below. -/
private theorem nativeBasisFormula_of_transport {i j : I}
    {D D' : SemanticDiagram (P i) R} {E E' : SemanticDiagram (P j) R}
    (hD : (⟨i,D'⟩ : IndexedSemanticDiagram P (R := R)) = ⟨i,D⟩)
    (hE : (⟨j,E'⟩ : IndexedSemanticDiagram P (R := R)) = ⟨j,E⟩)
    (f : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) ⟨i,D'⟩ ⟨j,E'⟩)
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) ⟨i,D⟩ ⟨j,E⟩)
    (v : Q.Vertex)
    (hmap : letI := indexedSemanticGroupoid (R := R) P Q same T
      f = eqToHom hD ≫ a ≫ eqToHom hE.symm) : NativeBasisFormula P Q same T f a v := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  exact (congrArg (fun f => originalBasis P Q same T f v) hmap).trans
    (originalBasis_whole_transport P Q same T hD hE a v)

/-- The actual candidate/native Hom equality instantiates the identical
named GL equation; all readout composition is proved on abstract Homs. -/
private theorem indexedCandidateNativeBasisFormula (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    ∀ {c d : IndexedDiagramCandidate P R} (a : c ⟶ d) (v : Q.Vertex),
      NativeBasisFormula (R := S) P Q same T
        (i := c.1) (j := d.1)
        (D := fiberObject P b (indexedCandidateObject P c))
        (D' := (c.2.mapCoefficients b).toSemantic)
        (E := fiberObject P b (indexedCandidateObject P d))
        (E' := (d.2.mapCoefficients b).toSemantic)
        ((indexedCandidateEvaluation (R := S) P Q same T).map
          ((indexedCandidateCoefficientFunctor P Q same T b).map a))
        ((indexedSemanticCoefficientFunctor P Q same T b).map
          ((indexedCandidateEvaluation (R := R) P Q same T).map a)) v := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  intro c d a v
  exact nativeBasisFormula_of_transport (R := S) P Q same T
    (i := c.1) (j := d.1)
    (D := fiberObject P b (indexedCandidateObject P c))
    (D' := (c.2.mapCoefficients b).toSemantic)
    (E := fiberObject P b (indexedCandidateObject P d))
    (E' := (d.2.mapCoefficients b).toSemantic)
    (indexedCoefficient_candidate_object P b c).symm
    (indexedCoefficient_candidate_object P b d).symm
    ((indexedCandidateEvaluation (R := S) P Q same T).map
      ((indexedCandidateCoefficientFunctor P Q same T b).map a))
    ((indexedSemanticCoefficientFunctor P Q same T b).map
      ((indexedCandidateEvaluation (R := R) P Q same T).map a)) v
    (indexedCandidateCoefficientFunctor_map_native P Q same T b a)

/-- On abstract original Homs this representation is exactly the full
original GL equality. The bridge is reflexivity, not an added premise. -/
theorem nativeBasisFormula_iff {i j : I}
    {D D' : SemanticDiagram (P i) R} {E E' : SemanticDiagram (P j) R}
    (f : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) ⟨i,D'⟩ ⟨j,E'⟩)
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) ⟨i,D⟩ ⟨j,E⟩)
    (v : Q.Vertex) :
    NativeBasisFormula P Q same T f a v ↔
      originalBasis P Q same T f v = originalBasis P Q same T a v := Iff.rfl

/-- The same evaluated candidate coefficient Hom has precisely the native
coefficient GL. NativeBasisFormula is the full equality displayed by the
reflexive bridge above; the original quantification and arguments are retained. -/
theorem indexedCandidateCoefficientFunctor_native_basis (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    ∀ {c d : IndexedDiagramCandidate P R} (a : c ⟶ d) (v : Q.Vertex),
      NativeBasisFormula (R := S) P Q same T
        (i := c.1) (j := d.1)
        (D := fiberObject P b (indexedCandidateObject P c))
        (D' := (c.2.mapCoefficients b).toSemantic)
        (E := fiberObject P b (indexedCandidateObject P d))
        (E' := (d.2.mapCoefficients b).toSemantic)
        ((indexedCandidateEvaluation (R := S) P Q same T).map
          ((indexedCandidateCoefficientFunctor P Q same T b).map a))
        ((indexedSemanticCoefficientFunctor P Q same T b).map
          ((indexedCandidateEvaluation (R := R) P Q same T).map a)) v := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  intro c d a v
  exact indexedCandidateNativeBasisFormula P Q same T b a v

/-- The complete original GL unit equality, with no omitted coordinates
or inverse data. This formula is shared to avoid expanding actual Hom data. -/
def BasisMapRingFormula {σ : Type u} {rank : σ → ℕ}
    (b : R →+* S) (target : PolynomialBasisFamily S rank)
    (source : PolynomialBasisFamily R rank) : Prop :=
  target = PolynomialBasisFamily.mapRing b source

/-- This full-GL representation is definitionally the original unit equality. -/
theorem basisMapRingFormula_iff {σ : Type u} {rank : σ → ℕ}
    (b : R →+* S) (target : PolynomialBasisFamily S rank)
    (source : PolynomialBasisFamily R rank) :
    BasisMapRingFormula b target source ↔
      target = PolynomialBasisFamily.mapRing b source := Iff.rfl

/-- Read the original full GLs of arbitrary original candidate Homs before
specializing the target Hom to a coefficient functor image. The native
readout equality used here is discharged by the existing theorem above. -/
private theorem candidateBasisMapFormula_of_native (b : R →ₐ[k] S) {i j : I}
    (c : CandidateDiagram (P i) R) (d : CandidateDiagram (P j) R)
    (c' : CandidateDiagram (P i) S) (d' : CandidateDiagram (P j) S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    ∀ (a : (⟨i,c⟩ : IndexedDiagramCandidate P R) ⟶ ⟨j,d⟩)
      (a' : (⟨i,c'⟩ : IndexedDiagramCandidate P S) ⟶ ⟨j,d'⟩) (v : Q.Vertex),
      NativeBasisFormula (R := S) P Q same T
        (i := i) (j := j)
        (D := fiberObject P b (indexedCandidateObject P ⟨i,c⟩)) (D' := c'.toSemantic)
        (E := fiberObject P b (indexedCandidateObject P ⟨j,d⟩)) (E' := d'.toSemantic)
        ((indexedCandidateEvaluation (R := S) P Q same T).map a')
        ((indexedSemanticCoefficientFunctor P Q same T b).map
          ((indexedCandidateEvaluation (R := R) P Q same T).map a)) v →
      BasisMapRingFormula b.toRingHom (indexedCandidateBasis P Q same T a' v)
        (indexedCandidateBasis P Q same T a v) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  intro a a' v h
  have hread :
      originalBasis P Q same T ((indexedCandidateEvaluation (R := S) P Q same T).map a') v =
      originalBasis P Q same T ((indexedSemanticCoefficientFunctor P Q same T b).map
        ((indexedCandidateEvaluation (R := R) P Q same T).map a)) v := h
  have coeff :
      originalBasis P Q same T ((indexedSemanticCoefficientFunctor P Q same T b).map
        ((indexedCandidateEvaluation (R := R) P Q same T).map a)) v =
      PolynomialBasisFamily.mapRing b.toRingHom
        (originalBasis P Q same T ((indexedCandidateEvaluation (R := R) P Q same T).map a) v) :=
    originalBasis_comparison P Q same T b ((indexedCandidateEvaluation (R := R) P Q same T).map a) v
  have target := indexedCandidateBasis_evaluation (R := S) P Q same T a' v
  have source := indexedCandidateBasis_evaluation (R := R) P Q same T a v
  exact target.symm.trans (hread.trans (coeff.trans
    (congrArg (PolynomialBasisFamily.mapRing b.toRingHom) source)))

/-- The candidate functor's own original full GL changes coefficients by
mapRing at every original index and Pi rank. BasisMapRingFormula is exactly
the full unit equality displayed by basisMapRingFormula_iff. -/
theorem indexedCandidateCoefficientFunctor_basis (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    ∀ {c d : IndexedDiagramCandidate P R} (a : c ⟶ d) (v : Q.Vertex),
      BasisMapRingFormula b.toRingHom
        (indexedCandidateBasis P Q same T ((indexedCandidateCoefficientFunctor P Q same T b).map a) v)
        (indexedCandidateBasis P Q same T a v) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  intro c d a v
  rcases c with ⟨i,c⟩
  rcases d with ⟨j,d⟩
  exact candidateBasisMapFormula_of_native P Q same T b c d
    (c.mapCoefficients b) (d.mapCoefficients b) a
    ((indexedCandidateCoefficientFunctor P Q same T b).map a) v
    (indexedCandidateCoefficientFunctor_native_basis P Q same T b a v)

/-- The exact full inverse-GL coefficient equality, with its original units. -/
def BasisInverseFormula {σ : Type u} {rank : σ → ℕ}
    (b : R →+* S) (target : PolynomialBasisFamily S rank)
    (source : PolynomialBasisFamily R rank) : Prop :=
  target⁻¹ = PolynomialBasisFamily.mapRing b source⁻¹

/-- The inverse formula retains the original complete inverse unit equality. -/
theorem basisInverseFormula_iff {σ : Type u} {rank : σ → ℕ}
    (b : R →+* S) (target : PolynomialBasisFamily S rank)
    (source : PolynomialBasisFamily R rank) :
    BasisInverseFormula b target source ↔
      target⁻¹ = PolynomialBasisFamily.mapRing b source⁻¹ := Iff.rfl

/-- The original mapRing group homomorphism transports the full inverse. -/
private theorem basisInverseFormula_of_map {σ : Type u} {rank : σ → ℕ}
    (b : R →+* S) (target : PolynomialBasisFamily S rank)
    (source : PolynomialBasisFamily R rank) (h : BasisMapRingFormula b target source) :
    BasisInverseFormula b target source := by
  change target = PolynomialBasisFamily.mapRing b source at h
  change target⁻¹ = PolynomialBasisFamily.mapRing b source⁻¹
  rw [h, map_inv]

/-- The inverse candidate matrices use the same coefficient map. Its named
formula is exactly the inverse unit equality in basisInverseFormula_iff. -/
theorem indexedCandidateCoefficientFunctor_basis_inverse (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    ∀ {c d : IndexedDiagramCandidate P R} (a : c ⟶ d) (v : Q.Vertex),
      BasisInverseFormula b.toRingHom
        (indexedCandidateBasis P Q same T ((indexedCandidateCoefficientFunctor P Q same T b).map a) v)
        (indexedCandidateBasis P Q same T a v) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  intro c d a v
  exact basisInverseFormula_of_map b.toRingHom _ _
    (indexedCandidateCoefficientFunctor_basis P Q same T b a v)

/-- The exact original coordinate equality for one forward GL entry. -/
def BasisEntryFormula {σ : Type u} {rank : σ → ℕ}
    (b : R →+* S) (target : PolynomialBasisFamily S rank)
    (source : PolynomialBasisFamily R rank) (s : σ) (i j : Fin (rank s)) : Prop :=
  (target s : Matrix (Fin (rank s)) (Fin (rank s)) S) i j =
    b ((source s : Matrix (Fin (rank s)) (Fin (rank s)) R) i j)

/-- The entry representation keeps the original coordinate equation literally. -/
theorem basisEntryFormula_iff {σ : Type u} {rank : σ → ℕ}
    (b : R →+* S) (target : PolynomialBasisFamily S rank)
    (source : PolynomialBasisFamily R rank) (s : σ) (i j : Fin (rank s)) :
    BasisEntryFormula b target source s i j ↔
      (target s : Matrix (Fin (rank s)) (Fin (rank s)) S) i j =
        b ((source s : Matrix (Fin (rank s)) (Fin (rank s)) R) i j) := Iff.rfl

/-- Read each original matrix entry from the original mapRing equality. -/
private theorem basisEntryFormula_of_map {σ : Type u} {rank : σ → ℕ}
    (b : R →+* S) (target : PolynomialBasisFamily S rank)
    (source : PolynomialBasisFamily R rank) (h : BasisMapRingFormula b target source)
    (s : σ) (i j : Fin (rank s)) : BasisEntryFormula b target source s i j := by
  change target = PolynomialBasisFamily.mapRing b source at h
  change (target s : Matrix (Fin (rank s)) (Fin (rank s)) S) i j =
    b ((source s : Matrix (Fin (rank s)) (Fin (rank s)) R) i j)
  rw [h]
  rfl

/-- Every original forward candidate matrix entry is carried by the original
ring map. BasisEntryFormula is the exact equation in basisEntryFormula_iff. -/
theorem indexedCandidateCoefficientFunctor_basis_entry (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    ∀ {c d : IndexedDiagramCandidate P R} (a : c ⟶ d) (v : Q.Vertex)
      (s : (theoryAtShape (P c.1) Q (same c.1) v).obj.signature.SortType)
      (i j : Fin (rankAtShape (P c.1) Q (same c.1) v s)),
      BasisEntryFormula b.toRingHom
        (indexedCandidateBasis P Q same T ((indexedCandidateCoefficientFunctor P Q same T b).map a) v)
        (indexedCandidateBasis P Q same T a v) s i j := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  intro c d a v s i j
  exact basisEntryFormula_of_map b.toRingHom _ _
    (indexedCandidateCoefficientFunctor_basis P Q same T b a v) s i j

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k]

/-- The original polynomial theory at a common-shape vertex is the same
original theory before its vertex label was transported. -/
theorem originalPolynomialTheoryAtShape_eq (P : PolynomialDiagramSpec k)
    (S : FiniteDiagramPresentation.{u}) (same : P.shape = S) (v : S.Vertex) :
    theoryAtShape P S same v =
      diagramPolynomialTheory P (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) v) := by
  cases same
  rfl

/-- The original prescribed rank is transported at the same original sort. -/
theorem originalRankAtShape_cast (P : PolynomialDiagramSpec k)
    (S : FiniteDiagramPresentation.{u}) (same : P.shape = S) (v : S.Vertex)
    (s : (theoryAtShape P S same v).obj.signature.SortType) :
    rankAtShape P S same v s =
      P.rank (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) v)
        (cast (congrArg (fun T : Theory.{u} => T.signature.SortType)
          (originalTheoryAtShape_eq P S same v)) s) := by
  cases same
  rfl

/-- Equality in the polynomial full subcategory keeps its actual underlying
original quotient theory equality. -/
theorem polynomialEqToHom_hom {A B : PolynomialTheory.{u}} (same : A = B) :
    (eqToHom same).hom = eqToHom (congrArg (fun T : PolynomialTheory.{u} => T.obj) same) := by
  cases same
  rfl

/-- Transporting the same whole interpretation across theory equalities
conjugates its quotient arrow by the same original equality isomorphisms. -/
theorem theoryOfInterpretation_cast {S T S' T' : Theory.{u}}
    (source : S = S') (target : T = T') (J : Interpretation S T) :
    Theory.ofInterpretation
        (cast (congrArg₂ (fun A B : Theory.{u} => Interpretation A B) source target) J) =
      eqToHom source.symm ≫ Theory.ofInterpretation J ≫ eqToHom target := by
  cases source
  cases target
  simp only [cast_eq, eqToHom_refl, Category.id_comp, Category.comp_id]

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The original common-shape whole model is the same original independent
vertex model, with only its original vertex label transported. -/
theorem originalTotalAtShape_eq (P : PolynomialDiagramSpec k)
    (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (D : SemanticDiagram P R) (v : S.Vertex) :
    totalAtShape P S same D v =
      diagramTotalModel D (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) v) := by
  cases same
  rfl

variable (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ j, (↑(P.extraEquation j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ j, (↑(P.unitValue j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Cspec" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

/-- The actual whole context semantic object has the same selected native
model before and after the common-shape label transport. No generated image
or extra native model is assumed in this identification. -/
theorem contextTotalAtShape_eq (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (D : SemanticDiagram P R) (v : S.Vertex) :
    totalAtShape Cspec S same
        (diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport D) v =
      contextSelectedTotalModel D
        (U (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) v)) := by
  cases same
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k]

/-- The selected original quotient representative at common-shape objects
is the same raw interpretation with only its original shape equalities. -/
theorem interpretationAtShape_class (P Q : PolynomialDiagramSpec k)
    (S : FiniteDiagramPresentation.{u}) (p : P.shape = S) (q : Q.shape = S) (a b : S.Vertex)
    (J : Interpretation
      (P.theory (cast (congrArg FiniteDiagramPresentation.Vertex p.symm) a))
      (Q.theory (cast (congrArg FiniteDiagramPresentation.Vertex q.symm) b))) :
    (ObjectProperty.homMk (Theory.ofInterpretation (interpretationAtShape P Q S p q a b J)) :
      theoryAtShape P S p a ⟶ theoryAtShape Q S q b) =
      eqToHom (originalPolynomialTheoryAtShape_eq P S p a) ≫
        ObjectProperty.homMk (Theory.ofInterpretation J) ≫
          eqToHom (originalPolynomialTheoryAtShape_eq Q S q b).symm := by
  apply ObjectProperty.hom_ext
  change Theory.ofInterpretation (interpretationAtShape P Q S p q a b J) =
    (eqToHom (originalPolynomialTheoryAtShape_eq P S p a)).hom ≫
      Theory.ofInterpretation J ≫ (eqToHom (originalPolynomialTheoryAtShape_eq Q S q b).symm).hom
  unfold interpretationAtShape
  rw [theoryOfInterpretation_cast
    (originalTheoryAtShape_eq P S p a).symm
    (originalTheoryAtShape_eq Q S q b).symm J,
    polynomialEqToHom_hom, polynomialEqToHom_hom]

variable {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))

/-- Read the original authored index representative before any context is
selected. It is the raw member fixed by the original index_base field. -/
def indexedOriginalRepresentative (A : IndexedContextInput P Q same T U)
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex) :=
  A.representatives.representative
    (⟨φ,𝟙 (show Paths Q.Vertex from v)⟩ : (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩)

/-- The original raw representative has precisely the prescribed original
Pi rank correspondence. This is read from T.rank_map, never from a module Iso. -/
theorem indexedOriginalRepresentativeRank (A : IndexedContextInput P Q same T U)
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex) :
    (P j).rank (originalVertexFromShape P Q same j v) ∘
        (indexedOriginalRepresentative P Q same T U A φ v).onSort =
      (P i).rank (originalVertexFromShape P Q same i v) := by
  funext s
  let x := cast (congrArg (fun S : Theory.{u} => S.signature.SortType)
    (originalTheoryAtShape_eq (P i) Q (same i) v).symm) s
  have baseMap := congrArg
    (fun f : theoryAtShape (P i) Q (same i) v ⟶ theoryAtShape (P j) Q (same j) v =>
      Theory.sortMap f.hom) (A.index_base φ v)
  have rank := (congrArg (rankAtShape (P j) Q (same j) v) (congrFun baseMap x)).trans
    (T.rank_map φ v x)
  rw [originalRankAtShape_cast (P j) Q (same j) v,
    originalRankAtShape_cast (P i) Q (same i) v] at rank
  change (P j).rank (originalVertexFromShape P Q same j v)
      (cast (congrArg (fun S : Theory.{u} => S.signature.SortType)
        (originalTheoryAtShape_eq (P j) Q (same j) v))
        ((interpretationAtShape (P i) (P j) Q (same i) (same j) v v
          (indexedOriginalRepresentative P Q same T U A φ v)).onSort x)) =
    (P i).rank (originalVertexFromShape P Q same i v)
      (cast (congrArg (fun S : Theory.{u} => S.signature.SortType)
        (originalTheoryAtShape_eq (P i) Q (same i) v)) x) at rank
  unfold interpretationAtShape at rank
  rw [interpretationCast_onSort
    (originalTheoryAtShape_eq (P i) Q (same i) v).symm
    (originalTheoryAtShape_eq (P j) Q (same j) v).symm
    (indexedOriginalRepresentative P Q same T U A φ v)] at rank
  dsimp only [x] at rank
  simpa only [cast_cast, cast_eq] using rank

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P Q : PolynomialDiagramSpec k) (S : FiniteDiagramPresentation.{u})
  (p : P.shape = S) (q : Q.shape = S)
  (D : SemanticDiagram P R) (E : SemanticDiagram Q R) (v : S.Vertex)

/-- Re-present the same original vertex Iso at its two actual original
finite-specification models, retaining its whole forward and inverse states. -/
def originalShapeIso (e : totalAtShape P S p D v ≅ totalAtShape Q S q E v) :
    diagramTotalModel D (cast (congrArg FiniteDiagramPresentation.Vertex p.symm) v) ≅
      diagramTotalModel E (cast (congrArg FiniteDiagramPresentation.Vertex q.symm) v) :=
  Iso.isoCongr (eqToIso (originalTotalAtShape_eq P S p D v))
    (eqToIso (originalTotalAtShape_eq Q S q E v)) e

/-- Whole model equality transports alter only the two corresponding theory
object presentations in the original base projection. -/
theorem originalShapeIso_base
    (e : totalAtShape P S p D v ≅ totalAtShape Q S q E v) :
    (originalShapeIso P Q S p q D E v e).hom.base =
      eqToHom (originalPolynomialTheoryAtShape_eq P S p v).symm ≫ e.hom.base ≫
        eqToHom (originalPolynomialTheoryAtShape_eq Q S q v) := by
  let forget := Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)
  change forget.map (eqToHom (originalTotalAtShape_eq P S p D v).symm ≫ e.hom ≫
      eqToHom (originalTotalAtShape_eq Q S q E v)) = _
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  rfl

/-- The original authored representative is still exactly the base of the
same original whole Iso after its common-shape presentations are removed. -/
theorem originalShapeIso_representative_base
    (e : totalAtShape P S p D v ≅ totalAtShape Q S q E v)
    (J : Interpretation
      (P.theory (cast (congrArg FiniteDiagramPresentation.Vertex p.symm) v))
      (Q.theory (cast (congrArg FiniteDiagramPresentation.Vertex q.symm) v)))
    (base : e.hom.base = ObjectProperty.homMk
      (Theory.ofInterpretation (interpretationAtShape P Q S p q v v J))) :
    (originalShapeIso P Q S p q D E v e).hom.base =
      ObjectProperty.homMk (Theory.ofInterpretation J) := by
  calc
    _ = eqToHom (originalPolynomialTheoryAtShape_eq P S p v).symm ≫ e.hom.base ≫
        eqToHom (originalPolynomialTheoryAtShape_eq Q S q v) :=
      originalShapeIso_base P Q S p q D E v e
    _ = eqToHom (originalPolynomialTheoryAtShape_eq P S p v).symm ≫
        ObjectProperty.homMk (Theory.ofInterpretation (interpretationAtShape P Q S p q v v J)) ≫
        eqToHom (originalPolynomialTheoryAtShape_eq Q S q v) :=
      congrArg (fun f => eqToHom (originalPolynomialTheoryAtShape_eq P S p v).symm ≫ f ≫
        eqToHom (originalPolynomialTheoryAtShape_eq Q S q v)) base
    _ = _ := by
      rw [interpretationAtShape_class]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]

/-- Every original prescribed representative-rank equality gives the exact
state rank used for full GL extraction at the original whole Iso. -/
def originalRepresentativeEndpointRanks {P Q : PolynomialDiagramSpec k}
    {a : P.shape.Vertex} {b : Q.shape.Vertex}
    (J : Interpretation (P.theory a) (Q.theory b))
    (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
    (e : diagramTotalModel D a ≅ diagramTotalModel E b)
    (base : e.hom.base = ObjectProperty.homMk (Theory.ofInterpretation J))
    (same : Q.rank b ∘ J.onSort = P.rank a) :
    (((polynomialTotalSemantics R).map e.hom.base.op.toLoc).toFunctor.obj
      (diagramTotalModel E b).fiber).1 = (diagramTotalModel D a).fiber.1 :=
  (PolynomialIndexedPoints.pullback_rank e.hom.base (diagramTotalModel E b).fiber).trans
    ((congrArg (fun f => Q.rank b ∘ f)
      ((congrArg (fun f => Theory.sortMap f.hom) base).trans
        (Theory.sortMap_ofInterpretation J))).trans same)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

local notation "CTctx" => indexedContextOriginalTheoryIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

/-- The original groupoid index induces the actual selected theory Iso.
The entire target Iso, including its inverse, comes from the derived original
supported theory functor rather than a supplied completed native action. -/
def indexedContextTheoryIso (A : IndexedContextInput P Q same T U)
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex) :
    contextSelectedPolynomialTheory (U i (originalVertexFromShape P Q same i v)) ≅
      contextSelectedPolynomialTheory (U j (originalVertexFromShape P Q same j v)) :=
  (eqToIso (supportedTheoryAtShape (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
    Q (same i) v)).symm ≪≫
  ((OriginalTheoryIndex.toTheoryIndex (P := Cctx) (Q := Q) (same := same) (CTctx A)).theory v).mapIso
    (asIso φ) ≪≫
  eqToIso (supportedTheoryAtShape (P j) (U j) (trees j) (closed j)
    (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j)
    Q (same j) v)

/-- The actual selected index Iso has precisely the original restricted
representative as its quotient base, including its original sort map. -/
theorem indexedContextTheoryIso_hom (A : IndexedContextInput P Q same T U)
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex) :
    (indexedContextTheoryIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport A φ v).hom =
      ObjectProperty.homMk (Theory.ofInterpretation (crossSelectedEquationInterpretation
        (U i (originalVertexFromShape P Q same i v))
        (U j (originalVertexFromShape P Q same j v))
        (A.supported.representative
          (⟨φ,𝟙 (show Paths Q.Vertex from v)⟩ :
            (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩)).restrictedInterpretation)) := by
  change eqToHom (supportedTheoryAtShape (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
      Q (same i) v).symm ≫
    (eqToHom (supportedTheoryAtShape (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
      Q (same i) v) ≫
    ObjectProperty.homMk (Theory.ofInterpretation (crossSelectedEquationInterpretation
      (U i (originalVertexFromShape P Q same i v))
      (U j (originalVertexFromShape P Q same j v))
      (A.supported.representative
        (⟨φ,𝟙 (show Paths Q.Vertex from v)⟩ :
          (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩)).restrictedInterpretation)) ≫
    eqToHom (supportedTheoryAtShape (P j) (U j) (trees j) (closed j)
      (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j)
      Q (same j) v).symm) ≫
    eqToHom (supportedTheoryAtShape (P j) (U j) (trees j) (closed j)
      (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j)
      Q (same j) v) = _
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

/-- Re-present the same arbitrary original vertex Iso at the actual Pi
models, before selecting contexts or extracting matrices. -/
def indexedOriginalVertexIso {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) (v : Q.Vertex) :
    PolynomialTotalTerminals.diagramTotalModel D.2 (vertexOriginal D.1 v) ≅
      PolynomialTotalTerminals.diagramTotalModel E.2 (vertexOriginal E.1 v) :=
  originalShapeIso (P D.1) (P E.1) Q (same D.1) (same E.1) D.2 E.2 v (a.vertexIso v)

/-- The re-presented Iso has exactly the same specified original authored
representative as base; index and generator declarations are not replaced. -/
theorem indexedOriginalVertexIso_base (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) (v : Q.Vertex) :
    (indexedOriginalVertexIso (P := P) (Q := Q) (same := same) (T := T) a v).hom.base =
      ObjectProperty.homMk (Theory.ofInterpretation
        (indexedOriginalRepresentative P Q same T U A a.index v)) :=
  originalShapeIso_representative_base (P D.1) (P E.1) Q (same D.1) (same E.1)
    D.2 E.2 v (a.vertexIso v) (indexedOriginalRepresentative P Q same T U A a.index v)
    ((a.vertex_base v).trans (A.index_base a.index v).symm)

/-- The original prescribed rank, not module dimension, supplies the
normalization used to read all full GL entries from the original vertex Iso. -/
def indexedOriginalVertexRanks (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) (v : Q.Vertex) :
    (((PolynomialTotalTerminals.polynomialTotalSemantics R).map
      (indexedOriginalVertexIso (P := P) (Q := Q) (same := same) (T := T) a v).hom.base.op.toLoc).toFunctor.obj
        (PolynomialTotalTerminals.diagramTotalModel E.2 (vertexOriginal E.1 v)).fiber).1 =
      (PolynomialTotalTerminals.diagramTotalModel D.2 (vertexOriginal D.1 v)).fiber.1 :=
  originalRepresentativeEndpointRanks (indexedOriginalRepresentative P Q same T U A a.index v)
    D.2 E.2 (indexedOriginalVertexIso (P := P) (Q := Q) (same := same) (T := T) a v)
    (indexedOriginalVertexIso_base P Q same T U A a v)
    (indexedOriginalRepresentativeRank P Q same T U A a.index v)

/-- Every original full GL entry is read from the same arbitrary original
whole native Iso, before retaining its original sorts. -/
def indexedOriginalVertexMatrices (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) (v : Q.Vertex) :
    PolynomialRealizations.PolynomialBasisFamily R ((P D.1).rank (vertexOriginal D.1 v)) :=
  PolynomialTotalTerminals.polynomialEndpointMatrices
    (SemanticChanges.TotalEndpointIso.ofIso
      (indexedOriginalVertexIso (P := P) (Q := Q) (same := same) (T := T) a v))
    (indexedOriginalVertexRanks P Q same T U A a v)

/-- Recover the same complete original primitive Hom from its whole Iso
at its specified original representative, keeping every algebra component. -/
def indexedOriginalVertexHom (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) (v : Q.Vertex) :
    PolynomialRealizations.NaturalLinearPrimitiveChange
      (indexedOriginalRepresentative P Q same T U A a.index v)
      (D.2.models (vertexOriginal D.1 v)) (E.2.models (vertexOriginal E.1 v)) :=
  crossDiagramOriginalHomEquiv (indexedOriginalRepresentative P Q same T U A a.index v) D.2 E.2
    ⟨(indexedOriginalVertexIso (P := P) (Q := Q) (same := same) (T := T) a v).hom,
      indexedOriginalVertexIso_base P Q same T U A a v⟩

/-- Actual original Hom preservation, raw original supports, and the same
original full GL derive the selected endpoint in the same actual context
models. No target native Iso or state square is an input. -/
def indexedContextSelectedEndpoint (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) (v : Q.Vertex) :
    SemanticChanges.TotalEndpointIso (PolynomialTotalTerminals.polynomialTotalSemantics R)
      (contextSelectedTotalModel D.2 (U D.1 (vertexOriginal D.1 v)))
      (contextSelectedTotalModel E.2 (U E.1 (vertexOriginal E.1 v))) :=
  crossContextEndpoint
    (U := U D.1 (vertexOriginal D.1 v)) (V := U E.1 (vertexOriginal E.1 v))
    (I := indexedOriginalRepresentative P Q same T U A a.index v)
    (support := A.supported.representative
      (⟨a.index,𝟙 (show Paths Q.Vertex from v)⟩ :
        (⟨D.1,v⟩ : I × Paths Q.Vertex) ⟶ ⟨E.1,v⟩))
    (D := D.2) (E := E.2) (H := indexedOriginalVertexHom P Q same T U A a v)
    (same := indexedOriginalRepresentativeRank P Q same T U A a.index v)
    (G := indexedOriginalVertexMatrices P Q same T U A a v)
    (values := fun K _ _ s x j => crossDiagramOriginalHomEquiv_endpoint_matrices
      (indexedOriginalRepresentative P Q same T U A a.index v) D.2 E.2
      (indexedOriginalVertexIso (P := P) (Q := Q) (same := same) (T := T) a v)
      (indexedOriginalVertexIso_base P Q same T U A a v)
      (indexedOriginalVertexRanks P Q same T U A a v)
      (indexedOriginalRepresentativeRank P Q same T U A a.index v) K s x j)
    (indexedContextTheoryIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport A a.index v)
    (indexedContextTheoryIso_hom P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport A a.index v)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedPoints

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals

variable {R : Type u} [CommRing R]
  (K : Type u) [CommRing K] [Algebra R K]

/-- A change of whole model presentation keeps a bijection of the same
original labelled state vectors. -/
theorem eqToHom_injective {X Y : TotalCategory (polynomialTotalSemantics R)} (same : X = Y) :
    Function.Injective (map K (eqToHom same)) := by
  cases same
  simpa only [eqToHom_refl, map_id] using (Function.injective_id : Function.Injective (id : Points K X → Points K X))

/-- Conjugating a whole native Iso by two presentation isomorphisms commutes
with the same original point maps before and after that conjugation. -/
theorem isoCongr_points {X Y X' Y' : TotalCategory (polynomialTotalSemantics R)}
    (source : X' ≅ X) (target : Y' ≅ Y) (e : X ≅ Y) (p : Points K X') :
    map K target.hom (map K (Iso.isoCongr source.symm target.symm e).hom p) =
      map K e.hom (map K source.hom p) := by
  have same : (Iso.isoCongr source.symm target.symm e).hom ≫ target.hom =
      source.hom ≫ e.hom := by
    change (source.hom ≫ e.hom ≫ target.inv) ≫ target.hom = source.hom ≫ e.hom
    simp only [Category.assoc, target.inv_hom_id, Category.comp_id]
  calc
    _ = map K ((Iso.isoCongr source.symm target.symm e).hom ≫ target.hom) p :=
      (congrFun (map_comp K _ _) p).symm
    _ = map K (source.hom ≫ e.hom) p := congrArg (fun f => map K f p) same
    _ = _ := congrFun (map_comp K _ _) p

end SHIGURE.ConstrainedChanges.PolynomialIndexedPoints

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

/-- Restrict each original independent object in its actual finite context.
The original index and every retained equation, parameter and unit are kept. -/
def indexedContextObject (D : IndexedSemanticDiagram P (R := R)) :
    IndexedSemanticDiagram Cctx (R := R) :=
  ⟨D.1, diagramContextSemantic (P D.1) (U D.1) (trees D.1) (closed D.1)
    (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1)
    (extraSupport D.1) (unitSupport D.1) D.2⟩

/-- The original whole vertex Hom is recovered from the same arbitrary
original primitive Hom, not a newly chosen map with the same matrix. -/
theorem indexedOriginalVertexHom_toTotal (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) (v : Q.Vertex) :
    (⟨ObjectProperty.homMk (Theory.ofInterpretation
        (indexedOriginalRepresentative P Q same T U A a.index v)),
      naturalChangeHomEquiv _ _ _ (indexedOriginalVertexHom P Q same T U A a v)⟩ :
      PolynomialTotalTerminals.diagramTotalModel D.2 (vertexOriginal D.1 v) ⟶
        PolynomialTotalTerminals.diagramTotalModel E.2 (vertexOriginal E.1 v)) =
      (indexedOriginalVertexIso (P := P) (Q := Q) (same := same) (T := T) a v).hom :=
  congrArg Subtype.val ((crossDiagramOriginalHomEquiv
    (indexedOriginalRepresentative P Q same T U A a.index v) D.2 E.2).symm_apply_apply
      ⟨(indexedOriginalVertexIso (P := P) (Q := Q) (same := same) (T := T) a v).hom,
        indexedOriginalVertexIso_base P Q same T U A a v⟩)

/-- The selected endpoint keeps the whole actual context Hom constructed
from the original arbitrary H, with its authored representative unchanged. -/
theorem indexedContextSelectedEndpoint_toHom (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) (v : Q.Vertex) :
    (indexedContextSelectedEndpoint P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A a v).toHom =
      crossDiagramContextTotalHom
        (U D.1 (vertexOriginal D.1 v)) (U E.1 (vertexOriginal E.1 v))
        (indexedOriginalRepresentative P Q same T U A a.index v)
        (A.supported.representative
          (⟨a.index,𝟙 (show Paths Q.Vertex from v)⟩ :
            (⟨D.1,v⟩ : I × Paths Q.Vertex) ⟶ ⟨E.1,v⟩))
        D.2 E.2 (indexedOriginalVertexHom P Q same T U A a v) := by
  dsimp only [indexedContextSelectedEndpoint]
  apply crossContextEndpoint_toHom

/-- Retained state points read the same full arbitrary original vertex Iso
on every coefficient algebra, before any common-shape presentation changes. -/
theorem indexedContextSelectedEndpoint_points (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) (v : Q.Vertex)
    (K : Type u) [CommRing K] [Algebra R K]
    (p : PolynomialIndexedPoints.Points K
      (contextSelectedTotalModel D.2 (U D.1 (vertexOriginal D.1 v)))) :
    contextPointsForget E.2 (U E.1 (vertexOriginal E.1 v)) K
      (PolynomialIndexedPoints.map K
        (indexedContextSelectedEndpoint P Q same T U trees closed fixedSorts fixedTotals
          fixedQuantities extraSupport unitSupport A a v).toHom p) =
      PolynomialIndexedPoints.map K
        (indexedOriginalVertexIso (P := P) (Q := Q) (same := same) (T := T) a v).hom
        (contextPointsForget D.2 (U D.1 (vertexOriginal D.1 v)) K p) := by
  rw [indexedContextSelectedEndpoint_toHom]
  exact (crossDiagramContextTotalHom_points
    (U D.1 (vertexOriginal D.1 v)) (U E.1 (vertexOriginal E.1 v))
    (indexedOriginalRepresentative P Q same T U A a.index v)
    (A.supported.representative
      (⟨a.index,𝟙 (show Paths Q.Vertex from v)⟩ :
        (⟨D.1,v⟩ : I × Paths Q.Vertex) ⟶ ⟨E.1,v⟩))
    D.2 E.2 (indexedOriginalVertexHom P Q same T U A a v) K p).trans
      (congrArg (fun h => PolynomialIndexedPoints.map K h
        (contextPointsForget D.2 (U D.1 (vertexOriginal D.1 v)) K p))
        (indexedOriginalVertexHom_toTotal P Q same T U A a v))

/-- Forget retained-name witnesses after the actual context vertex has been
put in the original common-shape presentation. -/
def indexedContextPointsForget (D : IndexedSemanticDiagram P (R := R))
    (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex) :
    PolynomialIndexedPoints.Points K
        (totalAtShape (Cctx D.1) Q (same D.1)
          (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities
            extraSupport unitSupport D).2 v) →
      PolynomialIndexedPoints.Points K (totalAtShape (P D.1) Q (same D.1) D.2 v) :=
  PolynomialIndexedPoints.map K (eqToHom
    (originalTotalAtShape_eq (P D.1) Q (same D.1) D.2 v).symm) ∘
  contextPointsForget D.2 (U D.1 (vertexOriginal D.1 v)) K ∘
  PolynomialIndexedPoints.map K (eqToHom
    (contextTotalAtShape_eq (P D.1) (U D.1) (trees D.1) (closed D.1)
      (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1)
      (extraSupport D.1) (unitSupport D.1) Q (same D.1) D.2 v))

omit [Groupoid I] in
/-- The actual context point forgetful map is injective; in particular its
use to prove whole native comparison equations loses no original component. -/
theorem indexedContextPointsForget_injective (D : IndexedSemanticDiagram P (R := R))
    (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex) :
    Function.Injective (indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport D K v) :=
  (PolynomialIndexedPoints.eqToHom_injective K _).comp
    ((contextPointsForget_injective D.2 (U D.1 (vertexOriginal D.1 v)) K).comp
      (PolynomialIndexedPoints.eqToHom_injective K _))

/-- The actual context vertex Iso is constructed from the same original
arbitrary H and full GL, followed only by the original presentation changes. -/
def indexedContextVertexIso (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) (v : Q.Vertex) :
    totalAtShape (Cctx D.1) Q (same D.1)
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport D).2 v ≅
      totalAtShape (Cctx E.1) Q (same E.1)
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport E).2 v :=
  Iso.isoCongr (eqToIso
    (contextTotalAtShape_eq (P D.1) (U D.1) (trees D.1) (closed D.1)
      (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1)
      (extraSupport D.1) (unitSupport D.1) Q (same D.1) D.2 v)).symm
    (eqToIso (contextTotalAtShape_eq (P E.1) (U E.1) (trees E.1) (closed E.1)
      (fixedSorts E.1) (fixedTotals E.1) (fixedQuantities E.1)
      (extraSupport E.1) (unitSupport E.1) Q (same E.1) E.2 v)).symm
    (indexedContextSelectedEndpoint P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A a v).toIso

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
