import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentIdentityRecord

/-! # The actual identity and collapse have different native pin actions -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open ActualModelExamples SheafPolynomialTwoThreeDescentExamples

/-- Represent any local change over the identity interpretation as a primitive arrow to compare the
two pin actions in Construction 8.8. -/
private abbrev chartGenerator (i : Fin 2)
    (H : SheafPolynomialChange (Interpretation.identity theory) (localModel i) (localModel i)) :
    chartNativeSource i ⟶ chartNativeSource i :=
  boundedSheafPolynomialPrimitiveEdge (S := chartTheory) (T := chartTheory)
    (Interpretation.identity theory) (localModel i) (localModel i) H

/-- The whole native identity-interpretation generator of the alternative record. -/
abbrev chartIdentityArrow (i : Fin 2) : chartNativeSource i ⟶ chartNativeSource i :=
  chartGenerator i (SheafPolynomialHom.id (localModel i)).toIdentityChange

/-- The whole original collapse generator of the admitted record. -/
abbrev chartCollapseArrow (i : Fin 2) : chartNativeSource i ⟶ chartNativeSource i :=
  chartGenerator i (localPrimitiveChange i)

/-- The native point functor tests all labelled columns of the original free line. -/
abbrev chartPinFunctor (i : Fin 2) :=
  PolynomialCandidateNativePins.functor (Marked.freeModuleSheaf (localCover.X i) 1)

/-- Compute a primitive arrow's action by postcomposition on rank-one points to distinguish collapse
from identity in Construction 8.8. -/
private theorem chartGenerator_pin (i : Fin 2)
    (H : SheafPolynomialChange (Interpretation.identity theory) (localModel i) (localModel i))
    (s : SortName) (p : Marked.freeModuleSheaf (localCover.X i) 1 ⟶ (localModel i).str.carrier s) :
    (chartPinFunctor i).map (chartGenerator i H) ⟨s, p⟩ = ⟨s, p ≫ H.onSort s⟩ :=
  PolynomialCandidateNativePins.map_representative
    (Marked.freeModuleSheaf (localCover.X i) 1)
    (T := chartTheory) (U := chartTheory)
    (LocallyFreePolynomialModels.ofBounded (localModel i))
    (LocallyFreePolynomialModels.ofBounded (localModel i))
    (Interpretation.identity theory)
    (LocallyFreePolynomialModels.boundedChangeHomEquiv (Interpretation.identity theory)
      (localModel i) (localModel i) H) s p

/-- The alternative generator acts identically on all actual labelled columns. -/
theorem chartIdentityArrow_pin (i : Fin 2) :
    (chartPinFunctor i).map (chartIdentityArrow i) = 𝟙 ((chartPinFunctor i).obj (chartNativeSource i)) := by
  funext x
  rcases x with ⟨s, p⟩
  exact (chartGenerator_pin i (SheafPolynomialHom.id (localModel i)).toIdentityChange s p).trans
    (congrArg (fun h => (⟨s, h⟩ : (chartPinFunctor i).obj (chartNativeSource i))) (Category.comp_id p))

/-- Use the D(2) state line to construct two distinct inputs with the same collapse image in the
Construction 8.8 test. -/
private abbrev stateCarrier := (localModel 0).str.carrier SortName.state

/-- Noninvertibility on the overlap forces the state identity on D(2) to differ from zero,
separating the Construction 8.8 test pins. -/
private theorem stateIdentity_ne_zero : (𝟙 stateCarrier) ≠ 0 := by
  intro zero
  apply nativeLocalCollapse_state_not_isIso
  have state : (nativeLocalCollapse 0).onSort SortName.state = 𝟙 stateCarrier :=
    (nativeLocalCollapse_state 0).trans zero.symm
  rw [state, (Scheme.Modules.pullback overlapToTwo).map_id stateCarrier]
  infer_instance

/-- On D(2), the original collapse identifies the prescribed state frame and
the zero column. The published noninvertibility on the actual overlap
ensures that the two state columns were distinct. -/
theorem chartCollapseArrow_pin_not_injective :
    ¬ Function.Injective ((chartPinFunctor 0).map (chartCollapseArrow 0)) := by
  intro injective
  let frame : Marked.freeModuleSheaf (localCover.X (0 : Fin 2)) 1 ⟶ stateCarrier := (chartStateFrame 0).hom
  have state : (localPrimitiveChange 0).onSort SortName.state = 0 := localCollapse_state 0
  let column (h : Marked.freeModuleSheaf (localCover.X (0 : Fin 2)) 1 ⟶ stateCarrier) :
      (chartPinFunctor 0).obj (chartNativeSource 0) := ⟨SortName.state, h⟩
  let zeroColumn : Marked.freeModuleSheaf (localCover.X (0 : Fin 2)) 1 ⟶ stateCarrier := 0
  have frameImage : frame ≫ (localPrimitiveChange 0).onSort SortName.state = zeroColumn := by
    rw [state, comp_zero]
  have zeroImage : zeroColumn ≫ (localPrimitiveChange 0).onSort SortName.state = zeroColumn :=
    zero_comp
  have same :
      (chartPinFunctor 0).map (chartCollapseArrow 0) (column frame) =
        (chartPinFunctor 0).map (chartCollapseArrow 0) (column zeroColumn) :=
    (chartGenerator_pin 0 (localPrimitiveChange 0) SortName.state frame).trans
      ((congrArg column (frameImage.trans zeroImage.symm)).trans
        (chartGenerator_pin 0 (localPrimitiveChange 0) SortName.state zeroColumn).symm)
  have vanished : frame = 0 := eq_of_heq (Sigma.mk.inj (injective same)).2
  apply stateIdentity_ne_zero
  calc
    _ = (chartStateFrame 0).inv ≫ frame := (chartStateFrame 0).inv_hom_id.symm
    _ = _ := by rw [vanished, comp_zero]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
