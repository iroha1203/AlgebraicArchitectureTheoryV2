import Formal.SHIGURE.Part4.DoubleDescent.PolySupportWritten
import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclRecovery

/-! # Two independent arguments of a single polynomial state sort -/

noncomputable section
namespace SHIGURE.PolySupport.Example
open AlgebraicGeometry CategoryTheory PolynomialRealizations
  DeclarationContext DeclarationContext.Selected DeclFields PolyBridge
  PolyDecl.Example SheafPolynomialBasicExamples

/-- The only named dependency in the two test equations. -/
def names : Set (Declaration presentation) := {.sort .state}

/-- A state variable can occur more than once. -/
abbrev state : SortName (closure names) :=
  ⟨.state, subset_closure _ (Set.mem_singleton _)⟩

/-- Take the actual state line from the three-sort zero model of Chapter 7. -/
def model : Whole (P := presentation) (fun _ => 1) zeroBounds base (closure names) :=
  realize ((res PolyDecl.Example.fields (show closure names ≤ full presentation from fun _ _ => Set.mem_univ _)).obj data)

/-- The scalar coefficient homomorphism on the integral base. -/
def coeff : ℤ →+* Γ(base, ⊤) := Int.castRingHom _

/-- Compare a variable with itself or with an independent variable of the same sort.
Keep the scalar equation asserting that one acts as identity. -/
def written (same : Bool) : Written ℤ presentation where
  refs := names
  plain := Unit
  equations _ := ⟨[state, state], state, .var .here,
    if same then .var .here else .var (.there .here)⟩
  arithmetic := Unit
  scalar _ := ⟨[state], state, ⟨.smul 1 (.var .here), .var .here⟩⟩

/-- The scalar action is the actual action on each pulled-back section. -/
theorem unit_scalar (same : Bool) :
    model.str.SatisfiesLaw coeff ((written same).scalar ()).2.2 := by
  intro T g x
  change (model.str.arithmetic coeff g).scale state 1 (x .here) = x .here
  apply (modulePointTopEquiv (model.str.carrier state) g).injective
  rw [SheafPolynomialStructure.arithmetic_scale, map_one, map_one, one_smul]

/-- A unit and a zero disprove the second equation on the identity test scheme. -/
theorem contrast :
    Holds coeff (written true) model ∧ ¬ Holds coeff (written false) model := by
  constructor
  · refine ⟨?_, fun _ => unit_scalar true⟩
    intro T g i
    exact (Law.holds_equality_totalValue_iff _ _ _).mpr (fun _ => rfl)
  · intro h
    have k := (Law.holds_equality_totalValue_iff _ _ _).mp (h.1 base (𝟙 _) ())
    let xs : Assignment (model.str.toStructure base (𝟙 _)).carrier [state, state] :=
      .cons unitPoint (.cons (0 : ModulePoint (model.str.carrier state) (𝟙 base)) .empty)
    exact unitPoint_ne_zero (k xs)

end SHIGURE.PolySupport.Example
