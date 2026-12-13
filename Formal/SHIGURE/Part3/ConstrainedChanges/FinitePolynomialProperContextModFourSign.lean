import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminalExamples

/-! # An actual sign identification of the original rich source modulo four

The original interpreted source has quartic mix `(x²+p)²`. Modulo four,
sign on its parameter preserves this operation on every coefficient algebra.
The original nullary parameter, quantity and observation are preserved too.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialNaturalMaps ActualModelExamples

/-- The original integer coefficient map to characteristic four. -/
def modFour : ℤ →ₐ[ℤ] ZMod 4 := Algebra.ofId ℤ (ZMod 4)

/-- The original independently supplied rich diagram over the test ring. -/
def diagramModFour : SemanticDiagram finiteSpec (ZMod 4) :=
  (semanticDiagramCoefficientFunctor (P := finiteSpec) modFour).obj diagram

/-- The same original source natural model after coefficient change. -/
private abbrev modFourSource := sourceModel.baseChange modFour.toRingHom

/-- Sign on the original parameter and identity on the other original sorts. -/
private def modFourSignFamily :
    NaturalLinearStateFamily (ZMod 4) (id : SortName → SortName) (fun _ => 1) (fun _ => 1)
  | .parameter =>
      { app := fun _ _ _ => -LinearMap.id
        naturality := fun f x j => by
          change f (-(x j)) = -(f (x j))
          exact map_neg f (x j) }
  | .state | .value =>
      { app := fun _ _ _ => LinearMap.id
        naturality := fun _ _ _ => rfl }

/-- The original parameter sign is its own inverse on every test algebra. -/
private theorem modFourSignFamily_comp :
    modFourSignFamily.comp modFourSignFamily =
      identityLinearStateFamily (ZMod 4) (fun _ : SortName => 1) := by
  apply NaturalLinearStateFamily.ext
  intro K _ _ s x
  funext j
  cases s with
  | parameter =>
      change -(-(x j)) = x j
      exact neg_neg _
  | state => rfl
  | value => rfl

/-- Both native state families of the same sign isomorphism. -/
private def modFourSignState : NaturalLinearStateIso (ZMod 4) (fun _ : SortName => 1) where
  hom := modFourSignFamily
  inv := modFourSignFamily
  hom_inv_id := modFourSignFamily_comp
  inv_hom_id := modFourSignFamily_comp

/-- The original rich mix at the source has the same quartic expression
after reduction, on every test algebra and every typed input tuple. -/
private theorem modFourSource_mix
    (K : Type) [CommRing K] [Algebra (ZMod 4) K]
    (xs : Assignment (fun _ : SortName => Fin 1 → K) [.state, .parameter]) (j : Fin 1) :
    (modFourSource.evaluate K).obj.total .mix xs j =
      ((xs .here 0) ^ 2 + xs (.there .here) 0) ^ 2 := by
  letI : Algebra ℤ K := Algebra.compHom K modFour.toRingHom
  let x := assignmentCoordinatesEquiv (sig := ActualModelExamples.signature)
    (fun _ => 1) K [SortName.state, SortName.parameter] xs
  change (sourceModel.val.total .mix).app K x ⟨j⟩ = _
  change ((targetModel.interpretationPullback richEquationInterpretation).val.total .mix).app
    K x ⟨j⟩ = _
  rw [NaturalModel.interpretationPullback_total_app]
  rfl

/-- The original rich observe carries the eighth-power term on its state input. -/
private theorem modFourSource_observe
    (K : Type) [CommRing K] [Algebra (ZMod 4) K]
    (xs : Assignment (fun _ : SortName => Fin 1 → K) [.state]) (j : Fin 1) :
    (modFourSource.evaluate K).obj.total .observe xs j = (((xs .here 0) ^ 2) ^ 2) ^ 2 := by
  letI : Algebra ℤ K := Algebra.compHom K modFour.toRingHom
  let x := assignmentCoordinatesEquiv (sig := ActualModelExamples.signature) (fun _ => 1) K [SortName.state] xs
  change ((targetModel.interpretationPullback richEquationInterpretation).val.total .observe).app
    K x ⟨j⟩ = _
  rw [NaturalModel.interpretationPullback_total_app]
  rfl

/-- The original nullary parameter value is zero before and after reduction. -/
private theorem modFourSource_zero
    (K : Type) [CommRing K] [Algebra (ZMod 4) K]
    (xs : Assignment (fun _ : SortName => Fin 1 → K) []) (j : Fin 1) :
    (modFourSource.evaluate K).obj.total .zero xs j = 0 := by
  letI : Algebra ℤ K := Algebra.compHom K modFour.toRingHom
  let x := assignmentCoordinatesEquiv (sig := ActualModelExamples.signature) (fun _ => 1) K [] xs
  change ((targetModel.interpretationPullback richEquationInterpretation).val.total .zero).app
    K x ⟨j⟩ = _
  rw [NaturalModel.interpretationPullback_total_app]
  rfl

/-- The original rich quantity uses the same fourth power of its state input. -/
private theorem modFourSource_quantity
    (K : Type) [CommRing K] [Algebra (ZMod 4) K]
    (xs : Assignment (fun _ : SortName => Fin 1 → K) [.state]) (j : Fin 1) :
    (modFourSource.evaluate K).obj.quantity () xs j = ((xs .here 0) ^ 2) ^ 2 := by
  letI : Algebra ℤ K := Algebra.compHom K modFour.toRingHom
  let x := assignmentCoordinatesEquiv (sig := ActualModelExamples.signature) (fun _ => 1) K [SortName.state] xs
  change ((targetModel.interpretationPullback richEquationInterpretation).val.quantity ()).app
    K x ⟨j⟩ = _
  rw [NaturalModel.interpretationPullback_quantity_app]
  rfl

/-- The original source operations and its underlying all-algebra Law model
admit the actual parameter sign after reduction modulo four. -/
private def sourceModFourSign : NaturalLinearModelIso modFourSource modFourSource where
  toNaturalLinearStateIso := modFourSignState
  total_comm K _ _ f xs := by
    funext j
    cases f with
    | mix =>
        change (modFourSource.evaluate K).obj.total .mix xs j =
          (modFourSource.evaluate K).obj.total .mix (xs.map (modFourSignFamily.app K)) j
        rw [modFourSource_mix, modFourSource_mix]
        change ((xs .here 0) ^ 2 + xs (.there .here) 0) ^ 2 =
          ((xs .here 0) ^ 2 + -(xs (.there .here) 0)) ^ 2
        have four : (4 : K) = 0 := by
          simpa only [map_ofNat, map_zero] using
            congrArg (algebraMap (ZMod 4) K) (show (4 : ZMod 4) = 0 from by decide)
        calc
          _ = ((xs .here 0) ^ 2 + -(xs (.there .here) 0)) ^ 2 +
              4 * (xs .here 0) ^ 2 * xs (.there .here) 0 := by ring
          _ = _ := by rw [four, zero_mul, zero_mul, add_zero]
    | zero =>
        change -((modFourSource.evaluate K).obj.total .zero xs j) =
          (modFourSource.evaluate K).obj.total .zero (xs.map (modFourSignFamily.app K)) j
        rw [modFourSource_zero, modFourSource_zero, neg_zero]
    | observe =>
        change (modFourSource.evaluate K).obj.total .observe xs j =
          (modFourSource.evaluate K).obj.total .observe (xs.map (modFourSignFamily.app K)) j
        exact (modFourSource_observe K xs j).trans
          (modFourSource_observe K (xs.map (modFourSignFamily.app K)) j).symm
  quantity_comm K _ _ q xs := by
    cases q
    funext j
    change (modFourSource.evaluate K).obj.quantity () xs j =
      (modFourSource.evaluate K).obj.quantity () (xs.map (modFourSignFamily.app K)) j
    exact (modFourSource_quantity K xs j).trans
      (modFourSource_quantity K (xs.map (modFourSignFamily.app K)) j).symm

/-- The original diagram coefficient action supplies exactly the model in
the sign construction. -/
private theorem diagramModFour_source : diagramModFour.models false = modFourSource :=
  semanticDiagramCoefficientFunctor_models modFour diagram false

/-- The same sign acts on the actual original extended diagram source. -/
def diagramModFourSign :
    NaturalLinearModelIso (diagramModFour.models false) (diagramModFour.models false) :=
  diagramModFour_source.symm ▸ sourceModFourSign

/-- The original parameter component of the actual diagram source sign. -/
theorem diagramModFourSign_parameter
    (K : Type) [CommRing K] [Algebra (ZMod 4) K] (x : Fin 1 → K) (j : Fin 1) :
    diagramModFourSign.hom.app K SortName.parameter x j = -(x j) := by
  have readout {M : NaturalModel (ZMod 4) ActualModelExamples.theory (fun _ => 1)}
      (same : M = modFourSource) :
      (same.symm ▸ sourceModFourSign : NaturalLinearModelIso M M).hom.app
        K SortName.parameter x j = -(x j) := by
    cases same
    rfl
  exact readout diagramModFour_source

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
