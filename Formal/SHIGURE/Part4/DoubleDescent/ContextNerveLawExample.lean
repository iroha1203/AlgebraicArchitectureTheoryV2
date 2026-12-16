import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveSupported
import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportLocalExample

/-! # Opposite inclusions on the same context transitions

The supported tensor example over the integers has one interpretation
and one support. Both presentations of its local data must accept the
forward inclusion and reject the reverse inclusion.
-/

noncomputable section
namespace SHIGURE.TensorSupport.Example
open AlgebraicGeometry CategoryTheory DeclarationContext TensorBridge Inclusion.Nerve

/-- The original tensor distinction survives in the category used by the grid. -/
theorem nerve_contrast (K : DeclarationCover (closure names))
    (joint : SupportCover.Together K (fun _ : Unit => names)) :
    let D := (fromWhole (Spec (CommRingCat.of ℤ)) K).obj model
    let A := ((encode _ (Inclusion.Native.meets _) _).obj D).obj
    supported (fun i => condition (𝟙 _) (family true i)) K A ∧
      ¬ supported (fun i => condition (𝟙 _) (family false i)) K A := by
  intro D A
  have h := local_contrast K joint
  exact ⟨(supported_iff _ K D).mpr h.1, fun n => h.2 ((supported_iff _ K D).mp n)⟩

end SHIGURE.TensorSupport.Example
