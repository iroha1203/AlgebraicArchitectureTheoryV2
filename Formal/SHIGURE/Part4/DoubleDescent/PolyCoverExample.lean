import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverComparison
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsMaps
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-! # The two differently framed integer charts of Proposition 7.9 -/

noncomputable section
namespace SHIGURE.PolyCover.Example
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PolynomialRealizations
open SheafPolynomialQuadraticExamples ActualModelExamples SheafPolynomialTwoThreeDescentExamples

/-- Forget the chosen coordinates and keep the actual pairwise transitions. -/
def framedPair : Data actualEquations (fun _ => 1) quadraticBounds localCover :=
  CoeffPairs.restrict localData

/-- The compatible collapse in the two different frames. -/
def collapse : framedPair ⟶ framedPair := CoeffPairs.restrictMap localCollapse

/-- The original state component is zero and the parameter is unchanged. -/
theorem collapse_readout (i : Fin 2) :
    (collapse.hom.hom i).onSort .state = 0 ∧
    (collapse.hom.hom i).onSort .parameter = 𝟙 _ :=
  ⟨localCollapse_state i, localCollapse_parameter i⟩

/-- A polynomial model isomorphism acts by isomorphisms on every sort. -/
private theorem state_iso {A : SheafPolynomialModel (localScheme 0) theory
    (fun _ => 1) quadraticBounds} (h : A ⟶ A) [IsIso h] : IsIso (h.onSort .state) := by
  refine ⟨(inv h).onSort .state, ?_, ?_⟩
  · rw [← sheafPolynomial_comp_onSort, IsIso.hom_inv_id, sheafPolynomial_id_onSort]
  · rw [← sheafPolynomial_comp_onSort, IsIso.inv_hom_id, sheafPolynomial_id_onSort]
    rfl

/-- The zero state map on the first chart stays noninvertible on D(6).
In particular the pairwise descent category keeps this noninvertible map. -/
theorem contrast : IsIso (𝟙 framedPair) ∧ ¬ IsIso collapse := by
  refine ⟨inferInstance, fun h => ?_⟩
  haveI : IsIso (localCollapse.hom 0) := (CoeffPairs.isIso_iff collapse).mp h (0 : Fin 2)
  haveI : IsIso ((localCollapse.hom 0).onSort .state) := state_iso _
  have eq : (nativeLocalCollapse 0).onSort .state = (localCollapse.hom 0).onSort .state :=
    (nativeLocalCollapse_state 0).trans (localCollapse_state 0).symm
  apply nativeLocalCollapse_state_not_isIso
  rw [eq]
  exact (Scheme.Modules.pullback overlapToTwo).map_isIso _

/-- The actual member of the descent category is recovered by a
finite locally free model on the base, with no frame chosen there. -/
theorem solution :
    ∃ A : SheafPolynomialModel _ (equationTheory actualEquations) (fun _ => 1) quadraticBounds,
      Nonempty ((comparison actualEquations (fun _ => 1) quadraticBounds localCover).obj A ≅
        framedPair) :=
  ⟨_, ⟨(comparison actualEquations (fun _ => 1) quadraticBounds localCover).objObjPreimageIso framedPair⟩⟩

end SHIGURE.PolyCover.Example
