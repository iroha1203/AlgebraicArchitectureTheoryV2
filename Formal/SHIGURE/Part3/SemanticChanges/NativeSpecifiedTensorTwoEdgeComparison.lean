import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeCoefficient
import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeCoefficientReadback
import Formal.SHIGURE.Part3.SemanticChanges.NativeTotalCoefficientCompositionReadback

/-! # The original specified coefficient compositor on the two actual changes -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate

open CategoryTheory

/-- The actual native specified total categories of the coefficient example. -/
abbrev OriginalTotal (R : CommAlgCat.{0} ℤ) :=
  TotalCategory (mixedSemantics theories R)

/-- Read the same original chain in the ambient specified total category. -/
noncomputable def originalAmbientChain : ChangeNerveGroupoid (OriginalTotal scalars) 2 :=
  (changeNerveMap (ambientInclusion scalars (sharedData scalars)) 2).obj originalChain

/-- Two successive applications of the actual ambient specified coefficient transport. -/
noncomputable abbrev stepwiseAmbient : OriginalTotal scalars ⥤ OriginalTotal twoScalars :=
  mixedTotalCoefficientChange theories toFour ⋙ mixedTotalCoefficientChange theories fourToTwo

/-- The application of ambient specified coefficient transport along the original composite. -/
noncomputable abbrev directAmbient : OriginalTotal scalars ⥤ OriginalTotal twoScalars :=
  mixedTotalCoefficientChange theories (toFour ≫ fourToTwo)

/-- Read the two-stage coefficient image of the whole fixed chain in the ambient specified total. -/
noncomputable def stepwiseAmbientChain : ChangeNerveGroupoid (OriginalTotal twoScalars) 2 :=
  (changeNerveMap stepwiseAmbient 2).obj originalAmbientChain

/-- Read the composite coefficient image of the whole fixed chain in the ambient specified total. -/
noncomputable def directAmbientChain : ChangeNerveGroupoid (OriginalTotal twoScalars) 2 :=
  (changeNerveMap directAmbient 2).obj originalAmbientChain

/-- Compose commuting readback squares before introducing the native coefficients. -/
private theorem compose_readback {A B C A' B' C' : Type*}
    [Category A] [Category B] [Category C] [Category A'] [Category B'] [Category C']
    (F : A ⥤ B) (G : B ⥤ C) (iA : A ⥤ A') (iB : B ⥤ B') (iC : C ⥤ C')
    (F' : A' ⥤ B') (G' : B' ⥤ C')
    (first : F ⋙ iB = iA ⋙ F') (second : G ⋙ iC = iB ⋙ G') :
    (F ⋙ G) ⋙ iC = iA ⋙ (F' ⋙ G') := by
  rw [Functor.assoc, second, ← Functor.assoc, first, Functor.assoc]

/-- A commuting functor square gives equal images of the whole abstract chain. -/
private theorem chain_image_square {A B C D : Type*}
    [Category A] [Category B] [Category C] [Category D]
    (F : A ⥤ B) (G : B ⥤ D) (P : A ⥤ C) (Q : C ⥤ D)
    (same : F ⋙ G = P ⋙ Q) (X : ChangeNerveGroupoid A 2) :
    (changeNerveMap G 2).obj ((changeNerveMap F 2).obj X) =
      (changeNerveMap Q 2).obj ((changeNerveMap P 2).obj X) :=
  congrArg (fun T : A ⥤ D => (changeNerveMap T 2).obj X) same

/-- Successive coefficient change and ambient inclusion act on the same whole fixed chain. -/
theorem stepwiseAmbientChain_fixed :
    (changeNerveMap (ambientInclusion twoScalars stepwiseData) 2).obj stepwiseChain =
      stepwiseAmbientChain :=
  chain_image_square stepwiseCoefficient (ambientInclusion twoScalars stepwiseData)
    (ambientInclusion scalars (sharedData scalars)) stepwiseAmbient
    (compose_readback (coefficient toFour (sharedData scalars)) (coefficient fourToTwo fourData)
      (ambientInclusion scalars (sharedData scalars)) (ambientInclusion fourScalars fourData)
      (ambientInclusion twoScalars stepwiseData)
      (mixedTotalCoefficientChange theories toFour) (mixedTotalCoefficientChange theories fourToTwo)
      (coefficient_ambient_square toFour (sharedData scalars))
      (coefficient_ambient_square fourToTwo fourData)) originalChain

/-- Direct coefficient change and ambient inclusion act on the same whole fixed chain. -/
theorem directAmbientChain_fixed :
    (changeNerveMap (ambientInclusion twoScalars directData) 2).obj directChain =
      directAmbientChain :=
  chain_image_square directCoefficient (ambientInclusion twoScalars directData)
    (ambientInclusion scalars (sharedData scalars)) directAmbient
    (coefficient_ambient_square (toFour ≫ fourToTwo) (sharedData scalars)) originalChain

/-- The original specified total coefficient composition from the native pseudofunctor. -/
noncomputable def ambientCoefficientComposition :
    type_of% (mixedTotalCoefficientComposition theories toFour fourToTwo) :=
  mixedTotalCoefficientComposition theories toFour fourToTwo

/-- The actual native specified coefficient compositor compares both reductions of the original fixed chain. -/
noncomputable def towerComparison : stepwiseAmbientChain ≅ directAmbientChain :=
  (changeNerveMapIso ambientCoefficientComposition 2).app originalAmbientChain

/-- The original compositor commutes with each edge, including the long composite. -/
theorem tower_comparison_edge (i j : Fin 3) (h : i ≤ j) :
    changeNerveEdge stepwiseAmbientChain i j h ≫ (towerComparison.hom.iso.app j).hom =
      (towerComparison.hom.iso.app i).hom ≫ changeNerveEdge directAmbientChain i j h :=
  changeNerveEdge_comparison towerComparison.hom i j h

/-- The total comparison uses the native specified coefficient comparison at the same theory index. -/
theorem ambient_coefficientComposition_hom (X : OriginalTotal scalars) :
    type_of% (TotalModificationTransport.coefficientComposition_hom
      (mixedCoefficientFamily theories) toFour fourToTwo X) :=
  TotalModificationTransport.coefficientComposition_hom (mixedCoefficientFamily theories)
    toFour fourToTwo X

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate
