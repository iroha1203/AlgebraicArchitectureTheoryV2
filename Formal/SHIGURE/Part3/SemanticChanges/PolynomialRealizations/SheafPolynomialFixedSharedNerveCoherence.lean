import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientCoherence

/-! # Original module comparisons on every fixed polynomial nerve -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open SheafContextFamilies NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X Y Z : Scheme.{u}}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- The original unit compares the two whole images of the strict fixed category. -/
def fixedUnitInclusionIso (U : NamedContext D K) (data : SharedModels X K) :
    coefficientTotal D U (𝟙 X) data ⋙
      Functor.Fiber.fiberInclusion (p := totalReduct D U X)
        (S := (SharedModels.pullback (𝟙 X)).obj data) ≅
    Functor.Fiber.fiberInclusion (p := totalReduct D U X) (S := data) := by
  let incl : FixedTotal D U data ⥤ TotalCategory (chosenModels D U.ctx X).toPseudoFunctor' :=
    Functor.Fiber.fiberInclusion
  change incl ⋙ totalCoefficientChange D U.ctx (𝟙 X) ≅ incl
  exact Functor.isoWhiskerLeft incl (totalCoefficientUnit D U.ctx X) ≪≫ Functor.rightUnitor incl

/-- The source and target datum of the tower are related by the original module pullback comparison. -/
def fixedTowerInclusionIso (U : NamedContext D K) (f : Y ⟶ X) (g : Z ⟶ Y)
    (data : SharedModels X K) :
    (coefficientTotal D U f data ⋙ coefficientTotal D U g ((SharedModels.pullback f).obj data)) ⋙
      Functor.Fiber.fiberInclusion (p := totalReduct D U Z)
        (S := (SharedModels.pullback g).obj ((SharedModels.pullback f).obj data)) ≅
    coefficientTotal D U (g ≫ f) data ⋙ Functor.Fiber.fiberInclusion (p := totalReduct D U Z)
      (S := (SharedModels.pullback (g ≫ f)).obj data) := by
  let incl : FixedTotal D U data ⥤ TotalCategory (chosenModels D U.ctx X).toPseudoFunctor' :=
    Functor.Fiber.fiberInclusion
  change incl ⋙ (totalCoefficientChange D U.ctx f ⋙ totalCoefficientChange D U.ctx g) ≅
    incl ⋙ totalCoefficientChange D U.ctx (g ≫ f)
  exact Functor.isoWhiskerLeft incl (totalCoefficientTower D U.ctx f g)

/-- The whole native unit compares all original chains and their comparisons. -/
def fixedCoefficientNerveUnit (U : NamedContext D K) (data : SharedModels X K) (n : ℕ) :=
  changeNerveMapIso (fixedUnitInclusionIso D U data) n

/-- The whole native tower compares all original chains and their comparisons. -/
def fixedCoefficientNerveTower (U : NamedContext D K) (f : Y ⟶ X) (g : Z ⟶ Y)
    (data : SharedModels X K) (n : ℕ) :=
  changeNerveMapIso (fixedTowerInclusionIso D U f g data) n

/-- At each original vertex the nerve unit is the same unit that lifts the shared datum's unit. -/
theorem fixedCoefficientNerveUnit_component (U : NamedContext D K) (data : SharedModels X K) {n : ℕ}
    (A : ChangeNerveGroupoid (FixedTotal D U data) n) (i : Fin (n + 1)) :
    (((fixedCoefficientNerveUnit D U data n).hom.app A).iso.app i).hom =
      (totalCoefficientUnit D U.ctx X).hom.app (A.of.obj i).val := by
  rw [show (((fixedCoefficientNerveUnit D U data n).hom.app A).iso.app i).hom =
    (fixedUnitInclusionIso D U data).hom.app (A.of.obj i) from
      changeNerveMapIso_component (fixedUnitInclusionIso D U data) n A i]
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- At each original vertex the nerve tower is the same tower that lifts the shared datum's tower. -/
theorem fixedCoefficientNerveTower_component (U : NamedContext D K) (f : Y ⟶ X) (g : Z ⟶ Y)
    (data : SharedModels X K) {n : ℕ}
    (A : ChangeNerveGroupoid (FixedTotal D U data) n) (i : Fin (n + 1)) :
    (((fixedCoefficientNerveTower D U f g data n).hom.app A).iso.app i).hom =
      (totalCoefficientTower D U.ctx f g).hom.app (A.of.obj i).val :=
  changeNerveMapIso_component (fixedTowerInclusionIso D U f g data) n A i

/-- The original nerve comparison commutes with the same simplex operation on
both of its endpoint categories. -/
def nerveComparisonSimplexLaw {C E : Type*} [Category* C] [Category* E]
    {F G : C ⥤ E} (comparison : F ≅ G) {m n : SimplexCategory} (θ : m ⟶ n) : Prop :=
    Functor.isoWhiskerRight (changeNerveMapIso comparison n.len) (changeNerveSimplexMap E θ) =
      Functor.isoWhiskerLeft (changeNerveSimplexMap C θ) (changeNerveMapIso comparison m.len)

private theorem nerveComparisonSimplexLaw_holds {C E : Type*} [Category* C] [Category* E]
    {F G : C ⥤ E} (comparison : F ≅ G) {m n : SimplexCategory} (θ : m ⟶ n) :
    nerveComparisonSimplexLaw comparison θ :=
  changeNerveMapIso_simplex comparison θ

/-- Every simplex operation retains the whole native unit on the fixed chains. -/
theorem fixedCoefficientNerveUnit_simplex (U : NamedContext D K) (data : SharedModels X K)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    nerveComparisonSimplexLaw (fixedUnitInclusionIso D U data) θ :=
  nerveComparisonSimplexLaw_holds (fixedUnitInclusionIso D U data) θ

/-- Every simplex operation retains the whole native tower on the fixed chains. -/
theorem fixedCoefficientNerveTower_simplex (U : NamedContext D K) (f : Y ⟶ X) (g : Z ⟶ Y)
    (data : SharedModels X K) {m n : SimplexCategory} (θ : m ⟶ n) :
    nerveComparisonSimplexLaw (fixedTowerInclusionIso D U f g data) θ :=
  nerveComparisonSimplexLaw_holds (fixedTowerInclusionIso D U f g data) θ

end SHIGURE.PolynomialRealizations.FixedShared
