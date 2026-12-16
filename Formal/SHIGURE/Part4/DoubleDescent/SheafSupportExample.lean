import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportTest
import Formal.SHIGURE.Part1.ContextExamples
import Formal.SHIGURE.Part2.Recovery.ConstantFormulas

/-! # A local witness Law on a single sort of the Chapter 3 presentation -/

noncomputable section
namespace SHIGURE.SheafSupport.Example
open AlgebraicGeometry CategoryTheory Copying DeclFields SheafBridge Chapter3.OmittedLaw
open DeclarationContext.Selected

/-- Read just the shared sort. -/
abbrev support := scope (P := presentation) (.sort ())

/-- The shared sort belongs to this vocabulary. -/
abbrev sharedSort : SortName support := ⟨(), SheafBridge.retained _⟩

/-- Ask for a witness in the shared sort, with a specified positive predicate. -/
def witness (p : Formula (signature support) [sharedSort]) : Written presentation :=
  ⟨{Declaration.sort (P := presentation) ()}, ⟨[], .truth, .ex (s := sharedSort) (.conj .truth (.disj .falsehood p))⟩⟩

/-- Keep the actual declaration restriction of the Chapter 3 native example. -/
def labels := (names support).restrict constants

variable (B : Scheme.{0})

/-- The same structure is tested against both requirements. -/
def sample := decompose (B := B) (U := support) (constantStructure B labels)

/-- A witness exists for truth and cannot exist for falsehood on a nonempty base. -/
theorem contrast [Nonempty B] :
    (condition B (witness .truth)).test (sample B) ∧
    ¬ (condition B (witness .falsehood)).test (sample B) := by
  change (realize (sample B)).holdsLaw (witness .truth).statement ∧
    ¬ (realize (sample B)).holdsLaw (witness .falsehood).statement
  unfold sample
  rw [realize_decompose, constantStructure_holdsLaw_iff, constantStructure_holdsLaw_iff]
  refine ⟨fun _ _ => ⟨true, trivial, Or.inr trivial⟩, fun h => ?_⟩
  obtain ⟨_, _, h'⟩ := h Assignment.empty trivial
  exact h'.elim id id

end SHIGURE.SheafSupport.Example
