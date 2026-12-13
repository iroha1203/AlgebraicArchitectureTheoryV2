import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalCoherence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientNaturalEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputFiniteness
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputNaturality
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientMapPullback

/-! # A genuine quadratic operation on the actual structure line

The global coefficient over Spec ℤ is obtained from the polynomial X² by
both existing affine coefficient comparisons. Its operation is defined on
all test schemes by actual coefficient pullback and evaluation. Generic
extraction proves that this operation has degree two and fails degree one.

Implementation notes: the affine basis is used only to construct this
particular example's coefficient. The semantic operation retains arbitrary
scheme-valued points; no global basis on an arbitrary scheme is assumed.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.SheafPolynomialQuadraticExamples

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open SHIGURE.SemanticChanges

/-- The original integral affine test scheme used by the concrete examples. -/
def base : Scheme := Spec (.of ℤ)

/-- The chosen base is affine by its actual spectrum presentation. -/
instance base_isAffine : IsAffine base :=
  inferInstanceAs (IsAffine (Spec (.of ℤ)))

/-- The actual structure line, rather than a coordinate function type. -/
def line : base.Modules := unitModule base

/-- Proposition 7.9(3) quadratic fixture. Affineness of the integral spectrum lets the whole base
serve as a chart for reading the square coefficient. -/
abbrev chart : base.affineOpens := ⟨⊤, isAffineOpen_top _⟩

/-- The singleton basis identifies sections of the actual structure line with scalars. -/
def lineBasis : Module.Basis Unit Γ(base, ⊤) (line.val.obj (op ⊤)) :=
  Module.Basis.singleton Unit Γ(base, ⊤)

/-- Actual finite local freeness of the structure line follows from the existing rank-one theorem. -/
theorem line_finiteLocallyFree : IsFiniteLocallyFreeModule line :=
  (SheafPolynomialBasicExamples.zeroStructure_rank base ActualModelExamples.SortName.state).1

/-- The degree-two polynomial retained as a bounded polynomial, before coefficient reconstruction. -/
def squarePolynomial : MvPolynomial.restrictTotalDegree Unit Γ(base, ⊤) 2 :=
  by
    letI : Nontrivial Γ(base, ⊤) :=
      (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv.surjective.nontrivial
    exact ⟨MvPolynomial.X () ^ 2, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      (by rw [MvPolynomial.totalDegree_X_pow])⟩

/-- A real global symmetric coefficient section realizes the chosen quadratic polynomial.
Implementation notes: reconstruction uses the established affine section and basis
comparisons, so its all-test interpretation is the original coefficient operation. -/
def squareSection : (symmetricCoefficientSheaf line line 2).val.obj (op ⊤) :=
  (symmetricCoefficientSheaf_affineSectionEquiv line line line_finiteLocallyFree
    line_finiteLocallyFree chart 2).symm
      ((symmetricCoefficientBasisPolynomialEquiv lineBasis lineBasis 2).symm
        (fun _ => squarePolynomial))

/-- The coefficient defines an actual operation on every test scheme over the base. -/
def square : SheafNaturalMap line line :=
  symmetricCoefficientSectionNaturalMap line line line_finiteLocallyFree
    line_finiteLocallyFree 2 squareSection

/-- The independent generic degree predicate holds on all free affine charts. -/
theorem square_hasDegreeLE_two : HasSheafDegreeLE line line 2 square :=
  symmetricCoefficientSectionNaturalMap_degreeLE line line line_finiteLocallyFree
    line_finiteLocallyFree 2 squareSection

/-- All coefficient algebras read the quadratic on the actual pulled-back line as scalar squaring. -/
theorem square_affine (S : Type) [CommRing S] [Algebra Γ(base, ⊤) S] (x : Unit → S) :
    sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis S
      (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S)
        ((sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent
          chart lineBasis S).symm x)) () = x () ^ 2 := by
  have h := congrFun (symmetricCoefficientSectionApp_affine line line line_finiteLocallyFree
    line_finiteLocallyFree 2 squareSection chart lineBasis lineBasis S x) ()
  have hr : (homOfLE (show chart.1 ≤ ⊤ from le_top)).op = 𝟙 (op chart.1) :=
    Subsingleton.elim _ _
  rw [hr, (symmetricCoefficientSheaf line line 2).val.map_id] at h
  change _ = MvPolynomial.aeval x
    (symmetricCoefficientBasisPolynomialEquiv lineBasis lineBasis 2
      (symmetricCoefficientSheaf_affineSectionEquiv line line line_finiteLocallyFree
        line_finiteLocallyFree chart 2 squareSection) ()).val at h
  have readout : symmetricCoefficientBasisPolynomialEquiv lineBasis lineBasis 2
      (symmetricCoefficientSheaf_affineSectionEquiv line line line_finiteLocallyFree
        line_finiteLocallyFree chart 2 squareSection) = fun _ => squarePolynomial := by
    unfold squareSection
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [readout] at h
  simpa only [square, symmetricCoefficientSectionNaturalMap, squarePolynomial,
    map_pow, MvPolynomial.aeval_X] using h

/-- An API lemma reads a singleton affine squaring formula at the formal generic algebra.
Its abstract scheme and section ring prevent expansion of the concrete spectrum presentation. -/
private theorem generic_square_of_affine_square {X : Scheme} (E : X.Modules)
    (qc : IsQuasiCoherentModule E) (U : X.affineOpens)
    (b : Module.Basis Unit Γ(X, U.1) (E.val.obj (op U.1))) (η : SheafNaturalMap E E)
    (h : ∀ (S : Type) [CommRing S] [Algebra Γ(X, U.1) S] (x : Unit → S),
      sheafAffineCoordinateApp η qc qc U b b S x () = x () ^ 2) :
    sheafAffineGenericPolynomial η qc qc U b b () = MvPolynomial.X () ^ 2 :=
  h (MvPolynomial Unit Γ(X, U.1)) MvPolynomial.X

/-- The full polynomial-algebra generic test extracts X² from the actual operation. -/
theorem square_generic :
    sheafAffineGenericPolynomial square line_finiteLocallyFree.quasiCoherent
      line_finiteLocallyFree.quasiCoherent chart lineBasis lineBasis () =
        MvPolynomial.X () ^ 2 := by
  exact generic_square_of_affine_square line line_finiteLocallyFree.quasiCoherent
    chart lineBasis square (fun S _ _ x => square_affine S x)

/-- The actual operation fails the separate degree-one predicate on Spec ℤ.
The counterexample uses formal generic coefficients, rather than only integer points. -/
theorem square_not_hasDegreeLE_one : ¬ HasSheafDegreeLE line line 1 square := by
  letI : Nontrivial Γ(base, ⊤) :=
    (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv.surjective.nontrivial
  intro h
  have hd := h line_finiteLocallyFree.quasiCoherent line_finiteLocallyFree.quasiCoherent
    chart Unit Unit lineBasis lineBasis ()
  rw [square_generic, MvPolynomial.totalDegree_X_pow] at hd
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hd

/-- On every original test scheme the actual quadratic sends zero to zero. -/
theorem square_zero (T : Scheme) (g : T ⟶ base) :
    square.app T g 0 = 0 := by
  have h : (SymmetricSheafDegreeExamples.zeroNaturalMap line line).comp square =
      SymmetricSheafDegreeExamples.zeroNaturalMap line line := by
    apply SheafNaturalMap.ext_affine_base_tests
    intro S _ _ x
    change square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S) 0 = 0
    let e := sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent
      chart lineBasis S
    have hz : e 0 = 0 := SymmetricSheafDegreeExamples.affinePointEquiv_zero _ _ _ _ _
    have hi : e.symm 0 = 0 := by
      apply e.injective
      rw [Equiv.apply_symm_apply, hz]
    apply e.injective
    funext j
    cases j
    change e (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S) 0) () = e 0 ()
    rw [hz]
    calc
      _ = e (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S)
          (e.symm (0 : Unit → S))) () :=
        congrArg (fun z : ModulePoint line (sheafAffineAlgebraTest chart S) =>
          e (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S) z) ()) hi.symm
      _ = 0 := by
        have hs : e (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S)
            (e.symm (0 : Unit → S))) () = (0 : S) ^ 2 :=
          square_affine S (0 : Unit → S)
        exact hs.trans (zero_pow (by decide : (2 : ℕ) ≠ 0))
  exact congrArg (fun η : SheafNaturalMap line line => η.app T g 0) h

/-- The state position of any original context supplies a genuine linear sheaf projection. -/
def stateProjection (Γ : List ActualModelExamples.signature.SortType)
    (v : Var Γ ActualModelExamples.SortName.state) :
    polynomialInputModule (fun _ => line) Γ ⟶ line :=
  inputCoproductProjection (fun _ : (Σ s, Var Γ s) => line) ⟨_, v⟩

/-- Precomposition of the actual quadratic with the original named state input.
The parameter input of the binary primitive remains an independent position. -/
def squareInput (Γ : List ActualModelExamples.signature.SortType)
    (v : Var Γ ActualModelExamples.SortName.state) :
    SheafNaturalMap (polynomialInputModule (fun _ => line) Γ) line :=
  (SheafNaturalMap.ofModuleHom (stateProjection Γ v)).comp square

/-- Reading the independently defined input operation retains the original typed assignment. -/
theorem squareInput_app (Γ : List ActualModelExamples.signature.SortType)
    (v : Var Γ ActualModelExamples.SortName.state) (T : Scheme) (g : T ⟶ base)
    (x : ModulePoint (polynomialInputModule (fun _ => line) Γ) g) :
    (squareInput Γ v).app T g x =
      square.app T g ((polynomialInputPointEquiv (fun _ => line) Γ g x).get v) := by
  change square.app T g (x ≫ (Scheme.Modules.pullback g).map (stateProjection Γ v)) = _
  rw [polynomialInputPointEquiv_apply]
  rfl

/-- The same degree-two predicate survives projection from each actual finite input sheaf. -/
theorem squareInput_bounded (Γ : List ActualModelExamples.signature.SortType)
    (v : Var Γ ActualModelExamples.SortName.state) :
    HasSheafDegreeLE (polynomialInputModule (fun _ => line) Γ) line 2 (squareInput Γ v) :=
  square_hasDegreeLE_two.precomp (stateProjection Γ v) line_finiteLocallyFree
    (polynomialInputModule_finiteLocallyFree _ Γ (fun _ => line_finiteLocallyFree))
    line_finiteLocallyFree 2

/-- The original many-sort signature has quadratic state dynamics and quantity, with zero observation.
Implementation notes: mix ignores its independent parameter coordinate in this example;
this is the original typed binary primitive, and its Law is proved with the native evaluator. -/
def quadraticStructure : SheafPolynomialStructure base ActualModelExamples.signature where
  carrier _ := line
  total
    | .mix => squareInput [.state, .parameter] .here
    | .zero => SymmetricSheafDegreeExamples.zeroNaturalMap _ _
    | .observe => SymmetricSheafDegreeExamples.zeroNaturalMap _ _
  quantity _ := squareInput [.state] .here

/-- Bounds retain the two nonlinear primitives, nullary parameter and independent observation. -/
def quadraticBounds : SheafPolynomialDegreeBounds ActualModelExamples.signature :=
  ⟨fun f => match f with | .mix => 2 | .zero => 0 | .observe => 0, fun _ => 2⟩

/-- Each primitive satisfies its independent degree predicate on every actual free affine chart. -/
theorem quadraticStructure_bounded : quadraticStructure.HasDegreeBounds quadraticBounds := by
  constructor
  · intro f
    cases f with
    | mix => exact squareInput_bounded _ _
    | zero => exact SymmetricSheafDegreeExamples.zero_hasDegreeLE_zero _ _
    | observe => exact SymmetricSheafDegreeExamples.zero_hasDegreeLE_zero _ _
  · intro q
    exact squareInput_bounded _ _

/-- The original actual binary primitive reads x² on all actual test schemes. -/
theorem quadraticStructure_mix (T : Scheme) (g : T ⟶ base)
    (a : Assignment (fun _ : ActualModelExamples.signature.SortType => ModulePoint line g)
      [.state, .parameter]) :
    (quadraticStructure.toStructure T g).total .mix a = square.app T g (a.get .here) := by
  change (squareInput [.state, .parameter] .here).app T g
    ((polynomialInputPointEquiv (fun _ => line) _ g).symm a) = _
  rw [squareInput_app, Equiv.apply_symm_apply]

/-- The original actual quantity reads the same quadratic on all actual test schemes. -/
theorem quadraticStructure_quantity (T : Scheme) (g : T ⟶ base)
    (a : Assignment (fun _ : ActualModelExamples.signature.SortType => ModulePoint line g)
      [.state]) :
    (quadraticStructure.toStructure T g).quantity () a = square.app T g (a.get .here) := by
  change (squareInput [.state] .here).app T g
    ((polynomialInputPointEquiv (fun _ => line) _ g).symm a) = _
  rw [squareInput_app, Equiv.apply_symm_apply]

/-- The original nonempty theory holds with its native term evaluator on every original test scheme. -/
theorem quadraticStructure_laws (T : Scheme) (g : T ⟶ base) :
    ActualModelExamples.theory.Holds (quadraticStructure.toStructure T g) := by
  intro name
  apply (Law.holds_equality_totalValue_iff ActualModelExamples.quantityTerm
    ActualModelExamples.mixAtZero _).2
  intro xs
  change (quadraticStructure.toStructure T g).quantity () _ =
    (quadraticStructure.toStructure T g).total .mix _
  rw [quadraticStructure_quantity, quadraticStructure_mix]
  rfl

/-- A genuine rank-one locally free polynomial model of the original many-sort theory. -/
def quadraticModel : SheafPolynomialModel base ActualModelExamples.theory
    (fun _ => 1) quadraticBounds :=
  ⟨quadraticStructure, fun s => SheafPolynomialBasicExamples.zeroStructure_rank base s,
    quadraticStructure_bounded, quadraticStructure_laws⟩

/-- The state map is zero while both actual shared parameter/value sheaves retain identity maps. -/
def collapseMaps : SheafPolynomialCarrierMaps
    (Interpretation.identity ActualModelExamples.theory) quadraticModel quadraticModel
  | .state => 0
  | .parameter => 𝟙 _
  | .value => 𝟙 _

/-- The nonlinear structure is preserved by the actual collapse on every original test scheme. -/
def collapseStructureMap (T : Scheme) (g : T ⟶ base) :
    StructureMap (quadraticStructure.toStructure T g) (quadraticStructure.toStructure T g) where
  onSort := collapseMaps.eval T g
  total_comm f xs := by
    cases f with
    | mix =>
      rw [quadraticStructure_mix, quadraticStructure_mix]
      change square.app T g (xs.get .here) ≫
          (Scheme.Modules.pullback g).map (0 : line ⟶ line) =
        square.app T g (xs.get .here ≫ (Scheme.Modules.pullback g).map (0 : line ⟶ line))
      rw [(Scheme.Modules.pullback g).map_zero, Limits.comp_zero, Limits.comp_zero, square_zero]
    | zero =>
      change (0 : ModulePoint line g) ≫ (Scheme.Modules.pullback g).map (𝟙 line) = 0
      exact Limits.zero_comp
    | observe =>
      change (0 : ModulePoint line g) ≫ (Scheme.Modules.pullback g).map (𝟙 line) = 0
      exact Limits.zero_comp
  relation_mem r := nomatch r
  partial_mem p := nomatch p
  partial_comm p := nomatch p
  quantity_comm q xs := by
    cases q
    rw [quadraticStructure_quantity, quadraticStructure_quantity]
    change square.app T g (xs.get .here) ≫
        (Scheme.Modules.pullback g).map (0 : line ⟶ line) =
      square.app T g (xs.get .here ≫ (Scheme.Modules.pullback g).map (0 : line ⟶ line))
    rw [(Scheme.Modules.pullback g).map_zero, Limits.comp_zero, Limits.comp_zero, square_zero]

/-- The original actual native model arrow obtained from the independently verified structure map. -/
def collapseModelHom (T : Scheme) (g : T ⟶ base) :
    quadraticModel.toModel T g ⟶
      (Interpretation.identity ActualModelExamples.theory).pullback.obj
        (quadraticModel.toModel T g) :=
  (ObjectProperty.homMk (collapseStructureMap T g) :
    quadraticModel.toModel T g ⟶ quadraticModel.toModel T g) ≫
      primitiveIdentityModelHom (quadraticModel.toModel T g)

/-- The native model arrow retains the raw sheaf components exactly. -/
theorem collapseModelHom_onSort (T : Scheme) (g : T ⟶ base) (s) (x) :
    (collapseModelHom T g).hom.onSort s x = collapseMaps.eval T g s x := by
  simp only [collapseModelHom, Model.comp_apply, primitiveIdentityModelHom_apply]
  rfl

/-- The original translated primitive graph conditions follow from the actual native arrow. -/
theorem collapse_preserves : SheafPolynomialPreserves
    (Interpretation.identity ActualModelExamples.theory) quadraticModel quadraticModel collapseMaps := by
  intro T g
  exact (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
    ⟨collapseModelHom T g, collapseModelHom_onSort T g⟩

/-- A genuine nonlinear polynomial change with arbitrary noninvertible state map and fixed shared sorts. -/
def collapseChange : SheafPolynomialChange
    (Interpretation.identity ActualModelExamples.theory) quadraticModel quadraticModel :=
  ⟨collapseMaps, collapse_preserves⟩

/-- The independently shared parameter component is literally the original module identity. -/
@[simp] theorem collapseChange_parameter : collapseChange.onSort .parameter = 𝟙 line := rfl

/-- The independent observation-value component is literally the original module identity. -/
@[simp] theorem collapseChange_value : collapseChange.onSort .value = 𝟙 line := rfl

/-- The quadratic model's actual state change is noninjective, witnessed by the same original unit section. -/
theorem collapseChange_not_injective :
    ¬ Function.Injective
      ((collapseChange.toPrimitiveChange base (𝟙 base)).comparison.onSort .state) := by
  intro h
  have same : (collapseChange.toPrimitiveChange base (𝟙 base)).comparison.onSort .state
      SheafPolynomialBasicExamples.unitPoint =
    (collapseChange.toPrimitiveChange base (𝟙 base)).comparison.onSort .state
      (0 : ModulePoint line (𝟙 base)) := by
    change SheafPolynomialBasicExamples.unitPoint ≫
        (Scheme.Modules.pullback (𝟙 base)).map (0 : line ⟶ line) =
      (0 : ModulePoint line (𝟙 base)) ≫
        (Scheme.Modules.pullback (𝟙 base)).map (0 : line ⟶ line)
    rw [(Scheme.Modules.pullback (𝟙 base)).map_zero, Limits.comp_zero, Limits.comp_zero]
  exact SheafPolynomialBasicExamples.unitPoint_ne_zero (h same)

end SHIGURE.PolynomialRealizations.SheafPolynomialQuadraticExamples
