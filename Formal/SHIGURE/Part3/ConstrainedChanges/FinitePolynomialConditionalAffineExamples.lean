import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineConsumer
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramComparisonExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearPrimitiveBasicExamples

/-! # Full original quadratic conditions with nonidentity external identification -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialDiagramComparisonExamples
  GeneralQuadraticExamples ActualModelExamples

/-- The same genuine sign-conjugate model still satisfies the original
closed fixed block: its only fixed primitive is the nullary zero operation. -/
private theorem sign_fixed_reduct :
    parameterSignModel.val.restrict MovingPrimitiveBasicExamples.fixedNames.val =
      MovingPrimitiveBasicExamples.fixedNatural := by
  apply NaturalStructure.ext
  · funext op
    apply ConstrainedChanges.PolynomialNaturalMaps.NaturalMap.ext
    intro K inst alg
    funext xs j
    change ((parameterSignBasis⁻¹.natural SortName.parameter).app K
      (0 : ULift.{0} (Fin 1) → K)) j = 0
    exact congrFun ((parameterSignBasis⁻¹.natural SortName.parameter).app K).map_zero j
  · funext quantity
    exact nomatch quantity

/-- Establish the actual-reduct formula on abstract structures first, so
no whole finite specification is unfolded while transporting the fixed zero. -/
private theorem actual_reduct_from_natural
    {sig fixedSig : Signature.{0}} [IsEmpty sig.Rel] [IsEmpty sig.Partial]
    [IsEmpty fixedSig.Rel] [IsEmpty fixedSig.Partial]
    {rank : sig.SortType → ℕ} (names : SignatureNames fixedSig sig)
    (A : NaturalStructure ℤ sig rank)
    (D : NaturalStructure ℤ fixedSig (rank ∘ names.onSort))
    (h : A.restrict names = D) (K : Type) [CommRing K] [Algebra ℤ K] :
    names.restrict (A.toStructure K) = D.toStructure K := by
  rw [← NaturalStructure.toStructure_restrict, h]

/-- Use the bounded sign model with identity edge maps and parameter one as the quadratic data for
the fixed target of Construction 8.8. -/
private def fullSignData : NaturalDiagramData quadraticSpec ℤ where
  models _ := parameterSignModel
  bounds _ := parameterSignModel_bounds
  edge _ := ⟨identityLinearStateFamily ℤ _, identityLinearStateFamily_preserves ℤ parameterSignModel⟩
  shared _ := by intro K inst alg sort hs x j; rfl
  parameters _ _ := 1

/-- Project the parameter summand of the coordinates in Definition 8.5 to evaluate the extra
equation and unit polynomial directly. -/
private theorem parameter_coordinate {P : PolynomialDiagramSpec ℤ}
    (D : NaturalDiagramData P ℤ) (p : P.Parameter)
    (j : Fin (P.rank (P.parameterVertex p) (P.parameterSort p))) :
    D.coordinates (.inr (.inr ⟨p,j⟩)) = D.parameters p j := rfl

/-- A rank-one parameter equal to one makes the quadratic example's extra polynomial vanish as
required by Definition 8.5. -/
private theorem full_parameter_equation (D : NaturalDiagramData quadraticSpec ℤ)
    (one : D.parameters () (0 : Fin 1) = 1) (i : quadraticSpec.EquationName) :
    MvPolynomial.aeval D.coordinates (quadraticSpec.extraEquation i) = 0 := by
  have polynomial : quadraticSpec.extraEquation i =
      (MvPolynomial.X (.inr (.inr ⟨(),(0 : Fin 1)⟩)) - 1 : MvPolynomial quadraticSpec.Coordinate ℤ) := rfl
  rw [polynomial, map_sub, MvPolynomial.aeval_X, map_one, parameter_coordinate, one, sub_self]

/-- Evaluate the quadratic unit polynomial at the prescribed parameter one to verify the unit
condition of Definition 8.5. -/
private theorem full_parameter_unit (D : NaturalDiagramData quadraticSpec ℤ)
    (one : D.parameters () (0 : Fin 1) = 1) (i : quadraticSpec.UnitName) :
    IsUnit (MvPolynomial.aeval D.coordinates (quadraticSpec.unitValue i)) := by
  have polynomial : quadraticSpec.unitValue i =
      (MvPolynomial.X (.inr (.inr ⟨(),(0 : Fin 1)⟩)) : MvPolynomial quadraticSpec.Coordinate ℤ) := rfl
  rw [polynomial, MvPolynomial.aeval_X, parameter_coordinate, one]
  exact isUnit_one

/-- A full original diagram retaining its original fixed block in addition
to Law, shared declarations, marked inverses, parameter, extra and unit locus. -/
def fullSignDiagram : SemanticDiagram quadraticSpec ℤ where
  toNaturalDiagramData := fullSignData
  relations r K _ _ sort x j := by
    cases r <;> simp only [NaturalDiagramData.pathFamily, fullSignData, quadraticSpec, inverseShape]
    all_goals
      dsimp only [diagramPathFamily]
      simp only [cast_eq, Fin.cast_eq_self]
      rfl
  fixed f K _ _ := by
    have actual := actual_reduct_from_natural MovingPrimitiveBasicExamples.fixedNames.val
      parameterSignModel.val MovingPrimitiveBasicExamples.fixedNatural sign_fixed_reduct K
    simpa only [Algebra.algebraMap_self, NaturalStructure.baseChange_id] using actual
  equations := full_parameter_equation fullSignData rfl
  units := full_parameter_unit fullSignData rfl

/-- Use one discrete translation index for the quadratic diagrams of Definition 8.5 so both sign
examples lie in the same family. -/
private abbrev family := fun _ : Discrete PUnit.{1} => quadraticSpec
/-- Take the quadratic specification's own shape to locate the source of the chosen generating edge
in Construction 8.8. -/
private abbrev shape := quadraticSpec.shape
/-- Reflexivity identifies the constant quadratic family's shape at its sole index for the indexed
endpoint of Construction 8.8. -/
private abbrev same := fun _ : Discrete PUnit.{1} => (rfl : quadraticSpec.shape = shape)
/-- Use the constant index data of Definition 8.5 for the quadratic theory so the shared parameter
is tested against all diagram comparisons. -/
private abbrev index := constantOriginalDiagramIndex quadraticSpec (Discrete PUnit.{1})

/-- Equip the integral quadratic diagrams with their indexed groupoid from Definition 8.5 to test
invariance of the marked point. -/
local instance : Groupoid (IndexedSemanticDiagram family (R := ℤ)) :=
  indexedSemanticGroupoid (R := ℤ) family shape same index

/-- Select the source of the forward generator over the integers to define the shared point and its
fixed identification in Construction 8.8. -/
private abbrev endpoint :=
  FinitePolynomialConditional.endpoint (R := ℤ) family shape same index homEdge .source

/-- The shared parameter declaration and original vector 1, before any
candidate quotation or fixed identification is chosen. -/
private def sharedName : SharedSourceNames quadraticSpec shape rfl () :=
  ⟨⟨homEdge,rfl⟩,⟨SortName.parameter,⟨false,rfl⟩⟩⟩

/-- The original parameter carrier point at every independently supplied model. -/
def pin (D : IndexedSemanticDiagram family (R := ℤ)) :
    PolynomialIndexedPoints.Points ℤ (endpoint.obj D).of :=
  ⟨SortName.parameter,fun _ => 1⟩

/-- Its preservation follows from the original shared-source condition,
with no assumption on a chosen subfamily of native comparisons. -/
theorem pin_preserved {D E : IndexedSemanticDiagram family (R := ℤ)} (γ : D ⟶ E) :
    (PolynomialIndexedPoints.functor ℤ).map (endpoint.map γ).iso.hom (pin D) = pin E := by
  exact γ.shared_source ℤ () ⟨sharedName,fun _ => 1⟩

/-- The genuine original target model is the single fixed realization. -/
def targetDiagram : IndexedSemanticDiagram family (R := ℤ) :=
  ⟨Discrete.mk PUnit.unit,fullSignDiagram⟩

/-- The original un-conjugated model remains an independent allowed object. -/
def sourceDiagram : IndexedSemanticDiagram family (R := ℤ) :=
  ⟨Discrete.mk PUnit.unit,quadraticSemantic⟩

/-- The fixed model is the actual selected endpoint of that original target. -/
def fixed := endpoint.obj targetDiagram

/-- Evaluate by transporting the actual marked point through the full
chosen identification, rather than evaluating the underlying record alone. -/
def value (x : EndpointFiber endpoint fixed) : PolynomialIndexedPoints.Points ℤ fixed.of :=
  (PolynomialIndexedPoints.functor ℤ).map x.iso.hom.iso.hom (pin x.fst)

/-- The fixed-identification equation and original shared-sort preservation
prove invariance of this identification-dependent evaluation. -/
theorem value_invariant {x y : EndpointFiber endpoint fixed} (γ : x ⟶ y) :
    value x = value y := by
  have equation := endpointFiber_hom_condition endpoint fixed γ
  have raw := congrArg (fun h => h.iso.hom) equation
  change (endpoint.map γ.fst).iso.hom ≫ y.iso.hom.iso.hom = x.iso.hom.iso.hom at raw
  unfold value
  rw [← raw, Functor.map_comp]
  exact congrArg ((PolynomialIndexedPoints.functor ℤ).map y.iso.hom.iso.hom)
    (pin_preserved γ.fst)

/-- The evaluation is defined on all independent fixed-endpoint objects. -/
def evaluation : EndpointFiber endpoint fixed ⥤ Discrete (PolynomialIndexedPoints.Points ℤ fixed.of) where
  obj x := Discrete.mk (value x)
  map γ := eqToHom (congrArg Discrete.mk (value_invariant γ))

/-- The same original subset condition asks for the fixed shared point 1. -/
def allowed : Set (PolynomialIndexedPoints.Points ℤ fixed.of) := {pin targetDiagram}

/-- The identity identification of the actual target satisfies the original
evaluation condition, by the actual total point functor's identity law. -/
theorem target_accepted :
    value (endpointFiberObj endpoint fixed targetDiagram (Iso.refl _)) ∈ allowed := by
  change (PolynomialIndexedPoints.functor ℤ).map (𝟙 _) (pin targetDiagram) = pin targetDiagram
  exact congrFun (PolynomialIndexedPoints.map_id ℤ (endpoint.obj targetDiagram).of) (pin targetDiagram)

/-- Assemble a same-theory native identification using the owning unit.
The models are abstract here so their structures are not unfolded by readout. -/
private def nativeTotalIso (T : PolynomialTheory.{0}) (A B : NaturalModels ℤ T.obj)
    (e : @CategoryTheory.Iso
      ((polynomialTotalSemantics ℤ).obj ⟨Opposite.op T⟩)
      ((polynomialTotalSemantics ℤ).obj ⟨Opposite.op T⟩).str A B) :
    (⟨T,A⟩ : TotalCategory (polynomialTotalSemantics ℤ)) ≅ ⟨T,B⟩ :=
  (show TotalEndpointIso (polynomialTotalSemantics ℤ) ⟨T,A⟩ ⟨T,B⟩ from
    { theoryIso := Iso.refl _
      stateIso := e ≪≫ (polynomialCoefficientFamily.theoryUnit (CommRingCat.of ℤ) T).app B }).toIso

/-- For a same-theory isomorphism over the integers, remove the theory unit to compute the signed
point in Construction 8.8. -/
private theorem nativeTotalIso_point (T : PolynomialTheory.{0}) (A B : NaturalModels ℤ T.obj)
    (e : @CategoryTheory.Iso
      ((polynomialTotalSemantics ℤ).obj ⟨Opposite.op T⟩)
      ((polynomialTotalSemantics ℤ).obj ⟨Opposite.op T⟩).str A B) (sort : T.obj.signature.SortType) (x : Fin (A.1 sort) → ℤ) :
    (PolynomialIndexedPoints.functor ℤ).map (nativeTotalIso T A B e).hom ⟨sort,x⟩ =
      (⟨sort,e.hom.val.app ℤ sort x⟩ : PolynomialIndexedPoints.Points ℤ ⟨T,B⟩) := by
  change (⟨sort,_⟩ : PolynomialIndexedPoints.Points ℤ ⟨T,B⟩) = ⟨sort,e.hom.val.app ℤ sort x⟩
  apply congrArg (fun y : Fin (B.1 sort) → ℤ =>
    (⟨sort,y⟩ : PolynomialIndexedPoints.Points ℤ ⟨T,B⟩))
  simp only [nativeTotalIso, TotalEndpointIso.toIso_hom, TotalEndpointIso.toHom,
    Iso.trans_hom, polynomialCoefficientFamily_theoryUnit, Iso.app_hom, eqToIso.hom,
    eqToHom_app, cast_eq]
  change (NaturalModels.compose e.hom
    (eqToHom (Functor.congr_obj (PolynomialTheory.modelPullback_id (R := ℤ) T).symm B))).val.app
      ℤ sort x = e.hom.val.app ℤ sort x
  simp only [NaturalModels.compose, NaturalModels.homOfNative_val,
    NaturalLinearStateFamily.comp_app, NaturalModels.eqToHom_apply, cast_eq]

/-- The sign map is an external endpoint identification; the original
internal shared/fixed comparison requirements are not relaxed. -/
def signEndpoint :
    diagramTotalModel (P := quadraticSpec) quadraticSemantic () ≅
      diagramTotalModel (P := quadraticSpec) fullSignDiagram () :=
  nativeTotalIso (diagramPolynomialTheory quadraticSpec ())
    ⟨quadraticSpec.rank (),quadraticSemantic.models ()⟩
    ⟨quadraticSpec.rank (),fullSignDiagram.models ()⟩
    (naturalModelCategoryIso parameterSignIso)

/-- The fixed identification may use the original sign isomorphism even
though it is rejected as an internal shared-sort comparison. -/
def signIdentification : endpoint.obj sourceDiagram ≅ fixed := Core.isoMk signEndpoint

/-- The sign-identified source reads the actual parameter carrier of its external map. -/
theorem sign_value :
    value (endpointFiberObj endpoint fixed sourceDiagram signIdentification) =
      (⟨SortName.parameter,parameterSignIso.hom.app ℤ SortName.parameter (fun _ => 1)⟩ :
        PolynomialIndexedPoints.Points ℤ fixed.of) :=
  nativeTotalIso_point (diagramPolynomialTheory quadraticSpec ())
    ⟨quadraticSpec.rank (),quadraticSemantic.models ()⟩
    ⟨quadraticSpec.rank (),fullSignDiagram.models ()⟩
    (naturalModelCategoryIso parameterSignIso) SortName.parameter (fun _ => 1)

/-- The same allowed-value predicate rejects the original sign-identified
source: its actual shared parameter coordinate is minus one. -/
theorem source_rejected :
    value (endpointFiberObj endpoint fixed sourceDiagram signIdentification) ∉ allowed := by
  intro equal
  have point := sign_value.symm.trans equal
  have coordinate := congrArg (fun p : PolynomialIndexedPoints.Points ℤ fixed.of =>
    match p with
    | ⟨SortName.parameter,x⟩ => x (0 : Fin 1)
    | ⟨SortName.state,_⟩ | ⟨SortName.value,_⟩ => 0) point
  apply parameterSign_parameter_nonidentity
  exact coordinate

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples
