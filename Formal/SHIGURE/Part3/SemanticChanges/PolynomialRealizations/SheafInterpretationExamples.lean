import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LocallyFreePolynomialModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPreservationExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationDegree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationDegreeExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.TotalTermDerivations

/-! # Nonlinear objects and arbitrary arrows in the actual locally free category

The existing quadratic object has mix x p = x² and zero observation, so
collapsing its state fixes both shared sorts and preserves every primitive.
The existing rank-one to rank-two inclusion fails preservation. Both facts
pass through the complete bounded-Hom equivalence into the actual category.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.SheafInterpretationExamples

open AlgebraicGeometry CategoryTheory
open ActualModelExamples LocallyFreePolynomialModels
open SheafPolynomialQuadraticExamples

/-- The existing genuinely nonlinear model as an actual degree-free semantic object. -/
def quadratic : LocallyFreePolynomialModels base theory := ofBounded quadraticModel

/-- The original rank-two state target, retaining its parameter and value carriers. -/
def rectangular : LocallyFreePolynomialModels base theory :=
  ofBounded (SheafPolynomialBasicExamples.rectangularTarget base)

/-- Every original primitive-preserving bounded collapse is an actual category arrow. -/
def collapse : quadratic ⟶ quadratic :=
  boundedHomEquiv quadraticModel quadraticModel
    (SheafPolynomialHom.ofIdentityChange collapseChange)

/-- The arbitrary noninvertible state component is retained as its whole actual zero sheaf map. -/
@[simp] theorem collapse_state : collapse.onSort .state = (0 : line ⟶ line) := rfl

/-- The independent shared parameter component remains the actual identity. -/
@[simp] theorem collapse_parameter : collapse.onSort .parameter = 𝟙 line := rfl

/-- The independent shared observation-value component remains the actual identity. -/
@[simp] theorem collapse_value : collapse.onSort .value = 𝟙 line := rfl

/-- Native evaluation of the new category retains the original noninjective state change. -/
theorem collapse_not_injective :
    ¬ Function.Injective (((LocallyFreePolynomialModels.evaluate base (𝟙 base)).map collapse).hom.onSort
      SortName.state) := by
  exact collapseChange_not_injective

/-- The same independent structure still fails its separate degree-one quantity predicate. -/
theorem quadratic_not_loweredQuantityBounds :
    ¬ quadratic.str.HasDegreeBounds SheafPolynomialPreservationExamples.loweredQuantityBounds :=
  SheafPolynomialPreservationExamples.quadraticStructure_not_loweredQuantityBounds

/-- The original rectangular raw family has no arrow in the degree-free semantic category.
The full bounded-Hom inverse would otherwise produce the already refuted primitive preservation. -/
theorem rectangularRawMaps_noHom :
    ¬ ∃ H : quadratic ⟶ rectangular,
      H.onSort = SheafPolynomialPreservationExamples.rectangularRawMaps := by
  rintro ⟨H, maps⟩
  let old := (boundedHomEquiv quadraticModel
    (SheafPolynomialBasicExamples.rectangularTarget base)).symm H
  have same : old.onSort = SheafPolynomialPreservationExamples.rectangularRawMaps := maps
  have preserves := old.toIdentityChange.preserves
  change SheafPolynomialPreserves (Interpretation.identity theory) quadraticModel
    (SheafPolynomialBasicExamples.rectangularTarget base) old.onSort at preserves
  exact SheafPolynomialPreservationExamples.rectangularRawMaps_not_preserves (same ▸ preserves)

/-- The existing many-sort vocabulary, with independently empty source Laws for this merged-sort test. -/
def mergedTheory : Theory := ⟨signature, Empty, fun name => nomatch name⟩

/-- The actual source retains the empty relation vocabulary. -/
instance mergedRelIsEmpty : IsEmpty mergedTheory.signature.Rel :=
  inferInstanceAs (IsEmpty signature.Rel)

/-- The actual source retains the empty partial vocabulary. -/
instance mergedPartialIsEmpty : IsEmpty mergedTheory.signature.Partial :=
  inferInstanceAs (IsEmpty signature.Partial)

/-- State and observation-value sorts are merged; the independent parameter sort is retained. -/
def mergedSort : SortName → SortName
  | .state => .state
  | .parameter => .parameter
  | .value => .state

/-- The binary replacement retains its original state and parameter input positions. -/
def binaryMix : Term signature [.state, .parameter] .state :=
  Term.app (sig := signature) (.total Total.mix)
    (Term.argsCons (sig := signature) (.var .here) (Term.argsCons (.var (.there .here)) Term.argsNil))

/-- An actual translation combines nested nonlinear quantities, a nullary primitive and merged sorts. -/
def mergedTranslation : Translation mergedTheory.signature theory.signature mergedSort where
  operation op := by
    cases op with
    | total f =>
      cases f with
      | mix => exact binaryMix
      | zero => exact (Translation.identity signature).operation (.total .zero)
      | observe => exact NaturalInterpretationDegreeExamples.twiceQuantity
    | quantity _ => exact NaturalInterpretationDegreeExamples.twiceQuantity
    | partialOp p => nomatch p
  relation r := nomatch r
  partialDomain p := nomatch p

/-- Original syntactic totality trees discharge every replacement; no semantic certificate is added. -/
def mergedInterpretation : Interpretation mergedTheory theory where
  onSort := mergedSort
  translation := mergedTranslation
  total f := Derivation.totalTermDefined (T := theory) (mergedTranslation.operation (.total f))
  quantity q := Derivation.totalTermDefined (T := theory) (mergedTranslation.operation (.quantity q))
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves name := nomatch name

/-- This sort map is genuinely noninjective, with the two original roles explicitly distinguished. -/
theorem mergedInterpretation_not_injective : ¬ Function.Injective mergedInterpretation.onSort := by
  intro injective
  have impossible : SortName.state = SortName.value := injective rfl
  cases impossible

/-- The new unrestricted category accepts the whole actual nonlinear interpretation. -/
def mergedPulled : LocallyFreePolynomialModels base mergedTheory :=
  quadratic.interpretationPullback mergedInterpretation

/-- Every original test sees the exact complete native interpretation model, with all source Laws. -/
theorem mergedPulled_native (Y : Scheme) (g : Y ⟶ base) :
    mergedPulled.toModel Y g = mergedInterpretation.pullback.obj (quadraticModel.toModel Y g) :=
  quadratic.interpretationPullback_toModel mergedInterpretation Y g

/-- The original nested quantity evaluator is the iterated actual square on every scheme-valued test. -/
theorem twiceQuantity_value (Y : Scheme) (g : Y ⟶ base)
    (xs : Assignment (fun _ : signature.SortType => ModulePoint line g) [.state]) :
    NaturalInterpretationDegreeExamples.twiceQuantity.totalValue (quadraticStructure.toStructure Y g) xs =
      square.app Y g (square.app Y g (xs.get .here)) := by
  change (quadraticStructure.toStructure Y g).quantity () _ = _
  rw [quadraticStructure_quantity]
  change square.app Y g ((quadraticStructure.toStructure Y g).quantity () _) = _
  rw [quadraticStructure_quantity]
  rfl

/-- Strict binding keeps and reuses the original intermediate quantity value on every test. -/
theorem letQuantity_value (Y : Scheme) (g : Y ⟶ base)
    (xs : Assignment (fun _ : signature.SortType => ModulePoint line g) [.state]) :
    NaturalInterpretationDegreeExamples.letQuantity.totalValue (quadraticStructure.toStructure Y g) xs =
      square.app Y g (square.app Y g (xs.get .here)) := by
  change (quadraticStructure.toStructure Y g).quantity () _ = _
  rw [quadraticStructure_quantity]
  change square.app Y g ((quadraticStructure.toStructure Y g).quantity () _) = _
  rw [quadraticStructure_quantity]
  rfl

/-- The independent all-test term-map API retains the original strict-binding evaluator. -/
theorem letNaturalMap_app (Y : Scheme) (g : Y ⟶ base)
    (x : ModulePoint (polynomialInputModule (fun _ : signature.SortType => line) [.state]) g) :
    (quadraticStructure.termNaturalMap NaturalInterpretationDegreeExamples.letQuantity).app Y g x =
      square.app Y g (square.app Y g ((polynomialInputPointEquiv (fun _ : signature.SortType => line) [SortName.state] g x).get .here)) :=
  letQuantity_value Y g _

/-- The actual interpreted observation reads q(q(x)) even though its source output sort was merged. -/
theorem mergedPulled_observe (Y : Scheme) (g : Y ⟶ base)
    (xs : Assignment (fun _ : signature.SortType => ModulePoint line g) [SortName.state]) :
    (mergedPulled.str.toStructure Y g).total Total.observe xs =
      square.app Y g (square.app Y g (xs.get .here)) := by
  have native := LocallyFreePolynomialModels.interpretationPullback_total_value
    (X := base) (S := mergedTheory) (T := theory) mergedInterpretation
    (ofBounded quadraticModel) Y g Total.observe xs
  let input : Assignment (fun _ : signature.SortType => ModulePoint line g) [SortName.state] :=
    Assignment.mapSorts (X := fun _ : signature.SortType => ModulePoint line g)
      (Γ := [SortName.state]) mergedSort xs
  change (mergedPulled.str.toStructure Y g).total Total.observe xs =
    NaturalInterpretationDegreeExamples.twiceQuantity.totalValue (quadraticStructure.toStructure Y g) input
    at native
  have evaluated := twiceQuantity_value Y g input
  exact native.trans evaluated

/-- All chart algebras read the actual nested sheaf operation as the fourth power. -/
theorem twiceSquare_affine (S : Type) [CommRing S] [Algebra Γ(base, ⊤) S] (x : Unit → S) :
    sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis S
      (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S)
        (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S)
          ((sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent
            chart lineBasis S).symm x))) () = x () ^ 4 := by
  let e := sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis S
  let inner := square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S) (e.symm x)
  have twice := square_affine S (e inner)
  have once : e inner () = x () ^ 2 := square_affine S x
  have final : e (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S) inner) () =
      (e inner ()) ^ 2 := by
    change e (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S) (e.symm (e inner))) () =
      (e inner ()) ^ 2 at twice
    rw [e.symm_apply_apply inner] at twice
    exact twice
  exact final.trans (by rw [once, ← pow_mul])

/-- Use the canonical spectrum global-sections algebra in the integer sheaf example. -/
local instance integerChartAlgebra : Algebra Γ(base, ⊤) ℤ :=
  (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv.toRingHom.toAlgebra

/-- The actual fourth-power sheaf operation differs from the square at the integer coordinate two. -/
theorem twiceSquare_ne_square_at_two :
    let e := sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis ℤ
    e (square.app (Spec (.of ℤ)) (sheafAffineAlgebraTest chart ℤ)
      (square.app (Spec (.of ℤ)) (sheafAffineAlgebraTest chart ℤ) (e.symm (fun _ => (2 : ℤ))))) () ≠
      e (square.app (Spec (.of ℤ)) (sheafAffineAlgebraTest chart ℤ) (e.symm (fun _ => (2 : ℤ)))) () := by
  change _ ≠ _
  rw [twiceSquare_affine, square_affine]
  norm_num

/-- The same actual interpretation retains the nullary parameter and its unique empty input. -/
theorem mergedPulled_zero (Y : Scheme) (g : Y ⟶ base) :
    (mergedPulled.str.toStructure Y g).total Total.zero Assignment.empty = (0 : ModulePoint line g) := by
  have native := LocallyFreePolynomialModels.interpretationPullback_total_value
    (X := base) (S := mergedTheory) (T := theory) mergedInterpretation
    (ofBounded quadraticModel) Y g Total.zero Assignment.empty
  exact native.trans rfl

/-- Pullback carries the original noninvertible all-test arrow into the new interpretation's actual category. -/
def mergedCollapse : mergedPulled ⟶ mergedPulled :=
  (LocallyFreePolynomialModels.interpretationPullbackFunctor mergedInterpretation).map collapse

/-- The retained parameter has its whole original identity, while the merged state remains a collapse. -/
theorem mergedCollapse_components :
    mergedCollapse.onSort .parameter = 𝟙 line ∧ mergedCollapse.onSort .state = (0 : line ⟶ line) :=
  ⟨rfl, rfl⟩

/-- The fixed-interpretation all-H equivalence also rejects the original invalid rectangular raw family. -/
theorem rectangularRawMaps_noInterpretedHom :
    ¬ ∃ H : quadratic ⟶ rectangular.interpretationPullback (Interpretation.identity theory),
      H.onSort = SheafPolynomialPreservationExamples.rectangularRawMaps := by
  rintro ⟨H, maps⟩
  let old := (boundedChangeHomEquiv (Interpretation.identity theory) quadraticModel
    (SheafPolynomialBasicExamples.rectangularTarget base)).symm H
  have same : old.onSort = SheafPolynomialPreservationExamples.rectangularRawMaps := maps
  exact SheafPolynomialPreservationExamples.rectangularRawMaps_not_preserves (same ▸ old.preserves)

open CategoryTheory.Limits

/-- An independent bounded polynomial used to reconstruct the actual fourth-power sheaf operation. -/
def quarticPolynomial : MvPolynomial.restrictTotalDegree Unit Γ(base, ⊤) 4 := by
  letI : Nontrivial Γ(base, ⊤) :=
    (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv.surjective.nontrivial
  exact ⟨MvPolynomial.X () ^ 4, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    (by rw [MvPolynomial.totalDegree_X_pow])⟩

/-- The existing C1 affine coefficient comparison constructs a genuine global quartic section. -/
def quarticSection : (symmetricCoefficientSheaf line line 4).val.obj (Opposite.op ⊤) :=
  (symmetricCoefficientSheaf_affineSectionEquiv line line line_finiteLocallyFree
    line_finiteLocallyFree chart 4).symm
      ((symmetricCoefficientBasisPolynomialEquiv lineBasis lineBasis 4).symm
        (fun _ => quarticPolynomial))

/-- Its operation is defined on all original test schemes by actual coefficient pullback and evaluation. -/
def quartic : SheafNaturalMap line line :=
  symmetricCoefficientSectionNaturalMap line line line_finiteLocallyFree line_finiteLocallyFree 4 quarticSection

/-- The actual quartic has the separate intrinsic degree-four predicate. -/
theorem quartic_hasDegreeLE_four : HasSheafDegreeLE line line 4 quartic :=
  symmetricCoefficientSectionNaturalMap_degreeLE line line line_finiteLocallyFree line_finiteLocallyFree 4 quarticSection

/-- All coefficient algebras read the actual quartic as x⁴. -/
theorem quartic_affine (S : Type) [CommRing S] [Algebra Γ(base, ⊤) S] (x : Unit → S) :
    sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis S
      (quartic.app (Spec (.of S)) (sheafAffineAlgebraTest chart S)
        ((sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent
          chart lineBasis S).symm x)) () = x () ^ 4 := by
  have h := congrFun (symmetricCoefficientSectionApp_affine line line line_finiteLocallyFree
    line_finiteLocallyFree 4 quarticSection chart lineBasis lineBasis S x) ()
  have top : (homOfLE (show chart.1 ≤ ⊤ from le_top)).op = 𝟙 (Opposite.op chart.1) :=
    Subsingleton.elim _ _
  rw [top, (symmetricCoefficientSheaf line line 4).val.map_id] at h
  change _ = MvPolynomial.aeval x
    (symmetricCoefficientBasisPolynomialEquiv lineBasis lineBasis 4
      (symmetricCoefficientSheaf_affineSectionEquiv line line line_finiteLocallyFree
        line_finiteLocallyFree chart 4 quarticSection) ()).val at h
  have readout : symmetricCoefficientBasisPolynomialEquiv lineBasis lineBasis 4
      (symmetricCoefficientSheaf_affineSectionEquiv line line line_finiteLocallyFree
        line_finiteLocallyFree chart 4 quarticSection) = fun _ => quarticPolynomial := by
    unfold quarticSection
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [readout] at h
  simpa only [quartic, symmetricCoefficientSectionNaturalMap, quarticPolynomial,
    map_pow, MvPolynomial.aeval_X] using h

/-- Generic extraction uses the original all-algebra evaluator, on an arbitrary affine chart. -/
private theorem genericPower_of_affinePower {X : Scheme} (E : X.Modules)
    (qc : SchemeDescent.IsQuasiCoherentModule E) (U : X.affineOpens)
    (b : Module.Basis Unit Γ(X, U.1) (E.val.obj (Opposite.op U.1)))
    (η : SheafNaturalMap E E) (n : ℕ)
    (values : ∀ (S : Type) [CommRing S] [Algebra Γ(X, U.1) S] (x : Unit → S),
      sheafAffineCoordinateApp η qc qc U b b S x () = x () ^ n) :
    sheafAffineGenericPolynomial η qc qc U b b () = MvPolynomial.X () ^ n :=
  values (MvPolynomial Unit Γ(X, U.1)) MvPolynomial.X

/-- The actual generic coefficient is X⁴, retaining the formal polynomial algebra. -/
theorem quartic_generic :
    sheafAffineGenericPolynomial quartic line_finiteLocallyFree.quasiCoherent
      line_finiteLocallyFree.quasiCoherent chart lineBasis lineBasis () = MvPolynomial.X () ^ 4 :=
  genericPower_of_affinePower line line_finiteLocallyFree.quasiCoherent chart lineBasis quartic 4
    (fun S _ _ x => quartic_affine S x)

/-- Formal generic coefficients refute degree two for the same independent actual operation. -/
theorem quartic_not_hasDegreeLE_two : ¬ HasSheafDegreeLE line line 2 quartic := by
  letI : Nontrivial Γ(base, ⊤) :=
    (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv.surjective.nontrivial
  intro bounded
  have degree := bounded line_finiteLocallyFree.quasiCoherent line_finiteLocallyFree.quasiCoherent
    chart Unit Unit lineBasis lineBasis ()
  rw [quartic_generic, MvPolynomial.totalDegree_X_pow] at degree
  exact (by decide : ¬ (4 : ℕ) ≤ 2) degree

/-- The existing actual nested square equals the independent quartic on every original test. -/
theorem square_comp_square_eq_quartic : square.comp square = quartic := by
  apply SheafNaturalMap.ext_affine_base_tests
  intro S _ _ x
  let e := sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis S
  apply e.injective
  funext j
  cases j
  have left := twiceSquare_affine S (e x)
  change e (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S)
    (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S) (e.symm (e x)))) () = (e x ()) ^ 4 at left
  rw [e.symm_apply_apply x] at left
  have right := quartic_affine S (e x)
  change e (quartic.app (Spec (.of S)) (sheafAffineAlgebraTest chart S) (e.symm (e x))) () = (e x ()) ^ 4 at right
  rw [e.symm_apply_apply x] at right
  exact left.trans right.symm

/-- The original unary source retains its true finite coproduct input. -/
abbrev unaryInput : base.Modules :=
  polynomialInputModule (fun _ : _root_.SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.signature.SortType => line) [()]

/-- Its only original argument is a genuine module-sheaf projection. -/
def unaryProjection : unaryInput ⟶ line :=
  inputCoproductProjection (fun _ : (Σ s : _root_.SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.signature.SortType, Var [()] s) => line) ⟨(), .here⟩

/-- The matching actual inclusion tests the entire original unary operation. -/
def unarySection : line ⟶ unaryInput :=
  Sigma.ι (fun _ : (Σ s : _root_.SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.signature.SortType, Var [()] s) => line) ⟨(), .here⟩

/-- The actual singleton inclusion and projection recover the original line identity. -/
theorem unarySection_projection : unarySection ≫ unaryProjection = 𝟙 line := by
  classical
  let A := fun _ : (Σ s : _root_.SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.signature.SortType, Var [()] s) => line
  letI : HasBiproduct A := HasBiproduct.of_hasCoproduct _
  simp [unarySection, unaryProjection, inputCoproductProjection, biproductIso, Category.assoc]

/-- The original true input is finite locally free by its finite list of positions. -/
theorem unaryInput_finiteLocallyFree : SchemeDescent.IsFiniteLocallyFreeModule unaryInput :=
  polynomialInputModule_finiteLocallyFree (fun _ : _root_.SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.signature.SortType => line) [()]
    (fun _ => line_finiteLocallyFree)

/-- Apply the previously written q(q(x)) interpretation to the independent actual quadratic model. -/
def unaryPulled : LocallyFreePolynomialModels base _root_.SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.theory :=
  quadratic.interpretationPullback NaturalInterpretationDegreeExamples.interpretation

/-- The whole actual source operation is the original nested square at its actual input projection. -/
theorem unaryPulled_total_map : unaryPulled.str.total () =
    (SheafNaturalMap.ofModuleHom unaryProjection).comp (square.comp square) := by
  apply SheafNaturalMap.ext
  intro W g x
  let xs : Assignment (fun _ : _root_.SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.signature.SortType => ModulePoint line g) [()] :=
    polynomialInputPointEquiv (fun _ : _root_.SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.signature.SortType => line) [()] g x
  have native := LocallyFreePolynomialModels.interpretationPullback_total_value
    (X := base) (S := _root_.SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.theory) (T := theory)
    NaturalInterpretationDegreeExamples.interpretation quadratic W g () xs
  let input : Assignment (fun _ : signature.SortType => ModulePoint line g) [SortName.state] :=
    Assignment.mapSorts (X := fun _ : signature.SortType => ModulePoint line g) (Γ := [()])
      NaturalInterpretationDegreeExamples.interpretation.onSort xs
  change (unaryPulled.str.total ()).app W g ((polynomialInputPointEquiv _ _ g).symm
    (polynomialInputPointEquiv _ _ g x)) =
      NaturalInterpretationDegreeExamples.twiceQuantity.totalValue (quadraticStructure.toStructure W g) input
    at native
  rw [Equiv.symm_apply_apply] at native
  have coordinate : input.get .here = x ≫ (Scheme.Modules.pullback g).map unaryProjection := by
    have retyped := Assignment.mapSorts_apply
      (X := fun _ : signature.SortType => ModulePoint line g) (Γ := [()])
      NaturalInterpretationDegreeExamples.interpretation.onSort xs (Var.here : Var [()] ())
    change input.get .here = xs.get .here at retyped
    exact retyped.trans (polynomialInputPointEquiv_apply
      (fun _ : _root_.SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.signature.SortType => line) [()] g x (Var.here : Var [()] ()))
  exact (native.trans (twiceQuantity_value W g input)).trans
    (congrArg (fun z => square.app W g (square.app W g z)) coordinate)

/-- Its independent numerical bounds retain the source's original unary primitive and empty quantity family. -/
def unaryBounds (n : ℕ) : SheafPolynomialDegreeBounds _root_.SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.signature :=
  ⟨fun _ => n, fun q => isEmptyElim q⟩

/-- Degree four holds for the entire actual pullback, without any coefficient extraction from C2. -/
theorem unaryPulled_hasDegreeFour : unaryPulled.str.HasDegreeBounds (unaryBounds 4) := by
  constructor
  · intro op
    cases op
    rw [unaryPulled_total_map, square_comp_square_eq_quartic]
    exact quartic_hasDegreeLE_four.precomp unaryProjection line_finiteLocallyFree
      unaryInput_finiteLocallyFree line_finiteLocallyFree 4
  · intro q
    exact isEmptyElim q

/-- Restricting the original input recovers the whole nested square on every actual test. -/
theorem unarySection_total_map :
    (SheafNaturalMap.ofModuleHom unarySection).comp (unaryPulled.str.total ()) = square.comp square := by
  rw [unaryPulled_total_map]
  apply SheafNaturalMap.ext
  intro W g x
  change square.app W g (square.app W g
    ((x ≫ (Scheme.Modules.pullback g).map unarySection) ≫
      (Scheme.Modules.pullback g).map unaryProjection)) = square.app W g (square.app W g x)
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, unarySection_projection,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The same actual pullback fails degree two by its formal generic quartic coefficient. -/
theorem unaryPulled_not_hasDegreeTwo : ¬ unaryPulled.str.HasDegreeBounds (unaryBounds 2) := by
  intro bounded
  have restricted := (bounded.1 ()).precomp unarySection unaryInput_finiteLocallyFree
    line_finiteLocallyFree line_finiteLocallyFree 2
  rw [unarySection_total_map, square_comp_square_eq_quartic] at restricted
  exact quartic_not_hasDegreeLE_two restricted

/-- D's independent original-term condition accepts the genuine degree-four substitution. -/
theorem unaryInterpretation_exact_four :
    SheafTranslationDegreeAt NaturalInterpretationDegreeExamples.interpretation quadratic (unaryBounds 4) :=
  (quadratic.interpretationPullback_hasDegreeBounds_iff NaturalInterpretationDegreeExamples.interpretation
    (unaryBounds 4)).1 unaryPulled_hasDegreeFour

/-- D's same exact condition rejects degree two for that original interpretation and actual target model. -/
theorem unaryInterpretation_not_exact_two :
    ¬ SheafTranslationDegreeAt NaturalInterpretationDegreeExamples.interpretation quadratic (unaryBounds 2) := by
  intro fits
  exact unaryPulled_not_hasDegreeTwo
    ((quadratic.interpretationPullback_hasDegreeBounds_iff NaturalInterpretationDegreeExamples.interpretation
      (unaryBounds 2)).2 fits)

end SHIGURE.PolynomialRealizations.SheafInterpretationExamples
