import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRecoverEvaluatedLoop
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSheafEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticAtlasLocusExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignLoop
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-! # A fixed integral solution and its translation in the arithmetic locus

## Implementation notes

The integral diagram admits the doubling Law. Lift the given swap
through the endpoint and value tests. Even observations which are
constant along this swap must retain it as a comparison.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample.ArithmeticTest

open CategoryTheory PolynomialCandidateIndexedExecution PolynomialSupportedTerminals DiagramLaws

local notation "G" => independentLawfulGroupoid translations integral
local notation "laws" => (fun _ : Loops => stateLaws 2)
local notation "gate" => sheafLocus laws translations prescription

/-- The independent object of Definition 8.5 with the doubling Law on its state. -/
abbrev doublingAdmitted :
    letI := G
    ObjectProperty.FullSubcategory gate :=
  letI := G
  ⟨original, positive⟩

variable (side : EndpointChoice)
local notation "edgeMap" => gatedIndependentIndexedEdge translations integral gate signEdge

/-- The same translation on the locus with the doubling Law. -/
def swapOnLaws :
    letI := G
    doublingAdmitted ⟶ doublingAdmitted :=
  letI := G
  ⟨signLoop.hom⟩

/-- The fixed end is unchanged even for the nonidentity translation. -/
private theorem swap_fixed :
    letI := G
    (edgeMap ⋙ side.functor _).map swapOnLaws = 𝟙 _ := by
  letI := G
  cases side <;> rfl

/-- Project to the translation group to distinguish the loop. -/
private theorem swap_nontrivial :
    letI := G
    swapOnLaws ≠ 𝟙 doublingAdmitted := by
  letI := G
  intro h
  exact signLoop_ne (congrArg (fun t : doublingAdmitted ⟶ doublingAdmitted =>
    (⟨t.hom⟩ : signAdmitted ⟶ signAdmitted)) h)

local notation "F" => (edgeMap ⋙ EndpointChoice.functor side _)
local notation "a" => Functor.obj F doublingAdmitted

/-- At the selected end the original identification still admits the swap. -/
theorem doublingEndpointLoop :
    letI := G
    let x := endpointFiberObj F a doublingAdmitted (Iso.refl _)
    ∃ m : x ⟶ x, m.fst = swapOnLaws ∧ m ≠ 𝟙 x := by
  letI := G
  intro x
  have h : (F).map swapOnLaws ≫ x.iso.hom = x.iso.hom := by
    rw [swap_fixed]
    exact Category.id_comp x.iso.hom
  let m := endpointFiberHom F a (x := x) (y := x) swapOnLaws h
  exact ⟨m, rfl, fun eq => swap_nontrivial (congrArg (fun t : x ⟶ x => t.fst) eq)⟩

/-- Corollary 8.9. The nonidentity loop survives in all arithmetic
solution words whenever the prescribed value passes the test. -/
theorem doublingSolutionLoop {Z : Type*} :
    letI := G
    let x := endpointFiberObj F a doublingAdmitted (Iso.refl _)
    ∀ (E : EndpointFiber F a ⥤ Discrete Z) (V : Set Z), (E.obj x).as ∈ V →
      ∃ (y : EvaluatedFiber E V) (f : y ⟶ y) (h : y.fst = x),
        (eqToHom h.symm ≫ f.fst ≫ eqToHom h).fst = swapOnLaws ∧
        (sheafSolutions laws translations prescription signEdge side a E V).inverse.map f ≠ 𝟙 _ := by
  letI := G
  intro x E V hv
  obtain ⟨m, hm, ne⟩ := doublingEndpointLoop side
  let e := sheafSolutions laws translations prescription signEdge side a E V
  obtain ⟨y, f, h, hf, different⟩ := recoverEvaluatedLoop E V e x m ne hv
  exact ⟨y, f, h, (congrArg (fun t : x ⟶ x => t.fst) hf).trans hm, different⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample.ArithmeticTest
