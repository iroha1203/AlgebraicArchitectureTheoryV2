import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsOrders
import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportLocalExample

/-! # Reversing a domain inclusion on the tensor grid of Definition 10.4 -/

noncomputable section
namespace SHIGURE.TensorGrid.Example
open AlgebraicGeometry CategoryTheory SchemeDescent DeclarationContext
  TensorSupport TensorSupport.Example
universe u v w t a b d
variable (C : FppfCover.{0,v} (Spec (CommRingCat.of ℤ)))
  (K : DeclarationCover (closure names)) (joint : SupportCover.Together K (fun _ : Unit => names))

include joint in
/-- Keep the same double family and the same zero equation. Only one
orientation of the domain inclusion holds on every cell of the grid. -/
theorem cell_contrast :
    let X := (coeffStage C K).restrict.obj model
    localLaws C K (𝟙 _) (family true) X ∧ ¬ localLaws C K (𝟙 _) (family false) X :=
  ⟨(laws_iff C K (𝟙 _) (family true) joint model).mp global_contrast.1,
    fun h => global_contrast.2 ((laws_iff C K (𝟙 _) (family false) joint model).mpr h)⟩

/-- The comparison of Theorem 10.6 applies to this actual family with its supported Law. -/
def recovered :
    let X : (localLaws C K (𝟙 _) (family true)).FullSubcategory :=
      ⟨(coeffStage C K).restrict.obj model, (cell_contrast C K joint).1⟩
    (lawUC C K (𝟙 _) (family true) joint X).obj ≅
      (lawCU C K (𝟙 _) (family true) joint X).obj :=
  (lawXi C K (𝟙 _) (family true) joint).app _

end SHIGURE.TensorGrid.Example
