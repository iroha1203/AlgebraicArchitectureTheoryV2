import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeExample
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeFixedTransport

/-! # The original whole comparison acts on the actual fixed chain images -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NativeFixedTotalGate

/-- Paste the two commuting inclusion squares to read successive scalar extensions in the ambient
category of Theorem 7.7. -/
private theorem compose_readback {A B C A' B' C' : Type*}
    [Category A] [Category B] [Category C] [Category A'] [Category B'] [Category C']
    (F : A ⥤ B) (G : B ⥤ C) (iA : A ⥤ A') (iB : B ⥤ B') (iC : C ⥤ C')
    (F' : A' ⥤ B') (G' : B' ⥤ C')
    (first : F ⋙ iB = iA ⋙ F') (second : G ⋙ iC = iB ⋙ G') :
    (F ⋙ G) ⋙ iC = iA ⋙ (F' ⋙ G') := by
  rw [Functor.assoc, second, ← Functor.assoc, first, Functor.assoc]

/-- Equal composite functors give the same degree-two chain, identifying the two routes through the
inclusion square in Theorem 7.7. -/
private theorem chain_image_square {A B C D : Type*}
    [Category A] [Category B] [Category C] [Category D]
    (F : A ⥤ B) (G : B ⥤ D) (P : A ⥤ C) (Q : C ⥤ D)
    (same : F ⋙ G = P ⋙ Q) (X : ChangeNerveGroupoid A 2) :
    (changeNerveMap G 2).obj ((changeNerveMap F 2).obj X) =
      (changeNerveMap Q 2).obj ((changeNerveMap P 2).obj X) :=
  congrArg (fun T : A ⥤ D => (changeNerveMap T 2).obj X) same

/-- The actual direct fixed chain includes into the original direct total chain. -/
theorem directFixedChain_inclusion :
    (changeNerveMap (ambientInclusion modTwoScalars sharedDirect) 2).obj directFixedChain =
      (changeNerveMap directChange 2).obj originalWholeChain :=
  chain_image_square directFixedChange (ambientInclusion modTwoScalars sharedDirect)
    (ambientInclusion scalars sharedData) directChange
    (fixtureCoefficient_ambient_square (modFour ≫ modFourToTwo) sharedData) originalChain

/-- The actual successive fixed chain includes into the original successive total chain. -/
theorem successiveFixedChain_inclusion :
    (changeNerveMap (ambientInclusion modTwoScalars sharedSuccessive) 2).obj successiveFixedChain =
      (changeNerveMap (firstChange ⋙ secondChange) 2).obj originalWholeChain :=
  chain_image_square successiveFixedChange (ambientInclusion modTwoScalars sharedSuccessive)
    (ambientInclusion scalars sharedData) (firstChange ⋙ secondChange)
    (compose_readback firstFixedChange secondFixedChange
      (ambientInclusion scalars sharedData) (ambientInclusion modFourScalars sharedModFour)
      (ambientInclusion modTwoScalars sharedSuccessive) firstChange secondChange
      (fixtureCoefficient_ambient_square modFour sharedData)
      (fixtureCoefficient_ambient_square modFourToTwo sharedModFour)) originalChain

/-- Transport the ambient coefficient isomorphism of Theorem 7.7 along both chain equalities to
compare the included fixed images. -/
private noncomputable def compareImages {C : Type*} [Category C] {X X' Y Y' : C}
    (xs : X = X') (ys : Y = Y') (e : X' ≅ Y') : X ≅ Y :=
  eqToIso xs ≪≫ e ≪≫ (eqToIso ys).symm

/-- The original coefficient composition compares the actual fixed chain images
in their common ambient category, retaining the full two-edge comparison. -/
noncomputable def fixedChainComparison :
    (changeNerveMap (ambientInclusion modTwoScalars sharedSuccessive) 2).obj successiveFixedChain ≅
      (changeNerveMap (ambientInclusion modTwoScalars sharedDirect) 2).obj directFixedChain :=
  compareImages successiveFixedChain_inclusion directFixedChain_inclusion chainComparison

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
