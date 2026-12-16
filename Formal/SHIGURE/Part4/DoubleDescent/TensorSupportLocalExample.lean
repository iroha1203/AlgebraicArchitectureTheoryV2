import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportComparison
import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportExample

/-! # A true and a false supported Law after declaration descent -/

noncomputable section
namespace SHIGURE.TensorSupport.Example
open AlgebraicGeometry CategoryTheory DeclarationContext DeclFields TensorBridge
open TensorDecl.Example (presentation)

/-- A fixed family on each of the two orientations of the inclusion. -/
def family (forward : Bool) (_ : Unit) := written forward

/-- In the full support, the field condition and the coefficient test agree. -/
theorem criterion (forward : Bool) :
    satisfies (𝟙 (Spec (CommRingCat.of ℤ))) (family forward) (closure names) model ↔
      (condition (𝟙 _) (written forward)).test (decompose (U := closure names) model) := by
  rw [satisfies_iff]
  exact ⟨fun h => h () le_rfl, fun h _ _ => h⟩

/-- The supports are the same, and only one orientation holds globally. -/
theorem global_contrast :
    satisfies (𝟙 (Spec (CommRingCat.of ℤ))) (family true) (closure names) model ∧
      ¬ satisfies (𝟙 (Spec (CommRingCat.of ℤ))) (family false) (closure names) model :=
  ⟨(criterion true).mpr supported_contrast.1,
    fun h => supported_contrast.2 ((criterion false).mp h)⟩

/-- The same distinction is detected by every joint cover. -/
theorem local_contrast (K : DeclarationCover (closure names))
    (joint : SupportCover.Together K (fun _ : Unit => names)) :
    let D := (fromWhole (Spec (CommRingCat.of ℤ)) K).obj model
    acceptsLocally (fun i => condition (𝟙 _) (family true i)) K D ∧
      ¬ acceptsLocally (fun i => condition (𝟙 _) (family false i)) K D :=
  ⟨(local_iff _ (family true) K joint model).mp global_contrast.1,
    fun h => global_contrast.2 ((local_iff _ (family false) K joint model).mpr h)⟩

end SHIGURE.TensorSupport.Example
