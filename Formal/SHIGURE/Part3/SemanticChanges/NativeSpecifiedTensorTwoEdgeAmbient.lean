import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeExample

/-! # The two original noninvertible edges of the ambient specified chain -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate

open CategoryTheory

/-- The actual native specified total category over a coefficient algebra. -/
abbrev OriginalTotal (R : CommAlgCat.{0} ℤ) :=
  TotalCategory (mixedSemantics theories R)

/-- Read the same original chain in the ambient specified total category. -/
noncomputable def originalAmbientChain : ChangeNerveGroupoid (OriginalTotal scalars) 2 :=
  (changeNerveMap (ambientInclusion scalars (sharedData scalars)) 2).obj originalChain

/-- Read noninvertibility of a mapped edge using its actual original arrow. -/
private theorem image_edge_noninvertible {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (X : ChangeNerveGroupoid C 2) (i j : Fin 3) (h : i ≤ j)
    {f : X.of.obj i ⟶ X.of.obj j} (eq : changeNerveEdge X i j h = f)
    (noninvertible : ¬ IsIso (F.map f)) :
    ¬ IsIso (changeNerveEdge ((changeNerveMap F 2).obj X) i j h) := by
  rw [changeNerveMap_edge, eq]
  exact noninvertible

/-- The two actual adjacent edges of the ambient specified chain are noninvertible. -/
theorem originalAmbientChain_adjacent_noninvertible :
    (¬ IsIso (changeNerveEdge originalAmbientChain 0 1 (by decide))) ∧
      (¬ IsIso (changeNerveEdge originalAmbientChain 1 2 (by decide))) :=
  ⟨image_edge_noninvertible (ambientInclusion scalars (sharedData scalars))
      originalChain 0 1 (by decide) originalChain_adjacent.1 (ambientOriginalEdge_noninvertible 3),
    image_edge_noninvertible (ambientInclusion scalars (sharedData scalars))
      originalChain 1 2 (by decide) originalChain_adjacent.2 (ambientOriginalEdge_noninvertible 5)⟩

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate
