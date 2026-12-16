import Formal.SHIGURE.Part4.DoubleDescent.PolySupportComparison
import Formal.SHIGURE.Part4.DoubleDescent.PolySupportExample

/-! # Detecting a failed polynomial equation in the declaration descent data -/

noncomputable section
namespace SHIGURE.PolySupport.Example
open AlgebraicGeometry CategoryTheory DeclarationContext DeclFields PolyBridge
open PolynomialRealizations.SheafPolynomialBasicExamples (base zeroBounds)
open PolyDecl.Example (presentation)

/-- One supported test including the ordinary and arithmetic parts. -/
def family (same : Bool) (_ : Unit) := written same

/-- On the full support the test is precisely the original pair of equations. -/
theorem criterion (same : Bool) :
    satisfies (fun _ => 1) zeroBounds coeff (family same) (closure names) model ↔
      Holds coeff (written same) model := by
  rw [satisfies_iff, ← test_whole]
  exact ⟨fun h => h () le_rfl, fun h _ _ => h⟩

/-- The two choices have the same carriers, support, degree profile and scalar Law. -/
theorem global_contrast :
    satisfies (fun _ => 1) zeroBounds coeff (family true) (closure names) model ∧
      ¬ satisfies (fun _ => 1) zeroBounds coeff (family false) (closure names) model :=
  ⟨(criterion true).mpr contrast.1, fun h => contrast.2 ((criterion false).mp h)⟩

/-- The distinction is visible on every declaration cover of the state context. -/
theorem local_contrast (K : DeclarationCover (closure names)) :
    let D := (fromWhole (fun _ => 1) zeroBounds base K).obj model
    acceptsLocally (fun i => condition (fun _ => 1) zeroBounds coeff (family true i)) K D ∧
      ¬ acceptsLocally (fun i => condition (fun _ => 1) zeroBounds coeff (family false i)) K D := by
  have joint : SupportCover.Together K (fun _ : Unit => names) := by
    intro _
    have keep : Declaration.sort (P := presentation) .state ∈ (closure names).declarations :=
      subset_closure _ (Set.mem_singleton _)
    exact ⟨K.index keep, Set.singleton_subset_iff.mpr (K.mem_index keep)⟩
  exact ⟨(local_iff _ _ _ (family true) K joint model).mp global_contrast.1,
    fun h => global_contrast.2 ((local_iff _ _ _ (family false) K joint model).mpr h)⟩

end SHIGURE.PolySupport.Example
