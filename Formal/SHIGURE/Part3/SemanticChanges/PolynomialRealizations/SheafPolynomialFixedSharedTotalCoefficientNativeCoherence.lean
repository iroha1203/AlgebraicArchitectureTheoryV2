import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientCoherence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativePullbackCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorTotalVerticalMaps

/-! # Coherence of the original whole total coefficient comparisons -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {W X Y Z : Scheme.{u}}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (U : D.ClosedContextFamily)

/-- The original total coefficient unit is the native vertical model unit.
API for totalCoefficientChange in Construction 7.4. The selected theories
come from the polynomial interpretations of Setting 7.1 with only total operations. -/
private theorem unitComponent (A : TotalCategory (chosenModels D U X).toPseudoFunctor') :
    (totalCoefficientUnit D U X).hom.app A =
      (Pseudofunctor.CoGrothendieck.ι (chosenModels D U X).toPseudoFunctor' A.base).map
        (((chosenCoefficientFamily D U).coefficientUnit (op X) A.base).hom.app A.fiber) :=
  totalCoefficientUnit_component D U A

/-- The original total coefficient compositor is the native vertical model compositor.
API for totalCoefficientChange in Construction 7.4. The selected theories
come from the polynomial interpretations of Setting 7.1 with only total operations. -/
private theorem towerComponent (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : TotalCategory (chosenModels D U X).toPseudoFunctor') :
    (totalCoefficientTower D U f g).hom.app A =
      (Pseudofunctor.CoGrothendieck.ι (chosenModels D U Z).toPseudoFunctor' A.base).map
        (((chosenCoefficientFamily D U).coefficientComposition f.op g.op A.base).hom.app A.fiber) :=
  totalCoefficientTower_component D U f g A

/-- Equality of original scheme arrows acts by the original vertical transport.
API for totalCoefficientChange in Construction 7.4. The selected theories
come from the polynomial interpretations of Setting 7.1 with only total operations. -/
private theorem totalPullbackCast {f g : Y ⟶ X} (same : f = g)
    (A : TotalCategory (chosenModels D U X).toPseudoFunctor') :
    eqToHom (congrArg (fun q => (totalCoefficientChange D U q).obj A) same) =
      (Pseudofunctor.CoGrothendieck.ι (chosenModels D U Y).toPseudoFunctor' A.base).map
        (eqToHom (congrArg (fun q => ((chosenCoefficientFamily D U).coefficientChange
          q.op A.base).obj A.fiber) same)) := by
  cases same
  simp only [eqToHom_refl]
  exact ((Pseudofunctor.CoGrothendieck.ι (chosenModels D U Y).toPseudoFunctor' A.base).map_id _).symm

/-- The original coefficient action on a vertical total arrow keeps its native component.
API for totalCoefficientChange in Construction 7.4. The selected theories
come from the polynomial interpretations of Setting 7.1 with only total operations. -/
private theorem coefficient_vertical (f : Y ⟶ X) (i : J)
    {A B : (chosenCoefficientFamily D U).fiber (op X) i} (H : A ⟶ B) :
    (totalCoefficientChange D U f).map
        ((Pseudofunctor.CoGrothendieck.ι (chosenModels D U X).toPseudoFunctor' i).map H) =
      (Pseudofunctor.CoGrothendieck.ι (chosenModels D U Y).toPseudoFunctor' i).map
        (((chosenCoefficientFamily D U).coefficientChange f.op i).map H) :=
  totalMap_vertical ((chosenCoefficientFamily D U).map f.op.toLoc) i H

/-- The two three-stage comparisons agree under the original scheme associativity.
API for totalCoefficientChange in Construction 7.4. The selected theories
come from the polynomial interpretations of Setting 7.1 with only total operations. -/
theorem totalCoefficientTower_assoc (f : Y ⟶ X) (g : Z ⟶ Y)
    (h : W ⟶ Z) (A : TotalCategory (chosenModels D U X).toPseudoFunctor') :
    (totalCoefficientChange D U h).map ((totalCoefficientTower D U f g).hom.app A) ≫
        (totalCoefficientTower D U (g ≫ f) h).hom.app A =
      (totalCoefficientTower D U g h).hom.app ((totalCoefficientChange D U f).obj A) ≫
        (totalCoefficientTower D U f (h ≫ g)).hom.app A ≫
          eqToHom (congrArg (fun q => (totalCoefficientChange D U q).obj A) (Category.assoc h g f)) := by
  rw [towerComponent, towerComponent, towerComponent, towerComponent,
    totalPullbackCast D U (Category.assoc h g f) A]
  rw [coefficient_vertical, ← Functor.map_comp, ← Functor.map_comp]
  let incl := Pseudofunctor.CoGrothendieck.ι (chosenModels D U W).toPseudoFunctor' A.base
  change incl.map _ = incl.map _ ≫ incl.map _
  rw [← Functor.map_comp]
  apply congrArg incl.map
  let T₀ := (ContextFamilies.chosenTheory D U).obj A.base
  letI : IsEmpty T₀.obj.signature.Rel := T₀.property.1
  letI : IsEmpty T₀.obj.signature.Partial := T₀.property.2
  exact nativePullback_assoc (T := T₀.obj) f g h A.fiber

/-- The total tower starting with identity agrees with the original pulled unit.
API for totalCoefficientChange in Construction 7.4. The selected theories
come from the polynomial interpretations of Setting 7.1 with only total operations. -/
theorem totalCoefficientTower_leftUnit (f : Y ⟶ X)
    (A : TotalCategory (chosenModels D U X).toPseudoFunctor') :
    (totalCoefficientTower D U (𝟙 X) f).hom.app A ≫
        eqToHom (congrArg (fun q => (totalCoefficientChange D U q).obj A) (Category.comp_id f)) =
      (totalCoefficientChange D U f).map ((totalCoefficientUnit D U X).hom.app A) := by
  rw [towerComponent, totalPullbackCast D U (Category.comp_id f) A, unitComponent,
    coefficient_vertical, ← Functor.map_comp]
  apply congrArg ((Pseudofunctor.CoGrothendieck.ι (chosenModels D U Y).toPseudoFunctor' A.base).map)
  let T₀ := (ContextFamilies.chosenTheory D U).obj A.base
  letI : IsEmpty T₀.obj.signature.Rel := T₀.property.1
  letI : IsEmpty T₀.obj.signature.Partial := T₀.property.2
  exact nativePullback_leftUnit (T := T₀.obj) f A.fiber

/-- The total tower ending with identity agrees with the original unit on the image.
API for totalCoefficientChange in Construction 7.4. The selected theories
come from the polynomial interpretations of Setting 7.1 with only total operations. -/
theorem totalCoefficientTower_rightUnit (f : Y ⟶ X)
    (A : TotalCategory (chosenModels D U X).toPseudoFunctor') :
    (totalCoefficientTower D U f (𝟙 Y)).hom.app A ≫
        eqToHom (congrArg (fun q => (totalCoefficientChange D U q).obj A) (Category.id_comp f)) =
      (totalCoefficientUnit D U Y).hom.app ((totalCoefficientChange D U f).obj A) := by
  rw [towerComponent, totalPullbackCast D U (Category.id_comp f) A, unitComponent,
    ← Functor.map_comp]
  apply congrArg ((Pseudofunctor.CoGrothendieck.ι (chosenModels D U Y).toPseudoFunctor' A.base).map)
  let T₀ := (ContextFamilies.chosenTheory D U).obj A.base
  letI : IsEmpty T₀.obj.signature.Rel := T₀.property.1
  letI : IsEmpty T₀.obj.signature.Partial := T₀.property.2
  exact nativePullback_rightUnit (T := T₀.obj) f A.fiber

end SHIGURE.PolynomialRealizations.FixedShared
