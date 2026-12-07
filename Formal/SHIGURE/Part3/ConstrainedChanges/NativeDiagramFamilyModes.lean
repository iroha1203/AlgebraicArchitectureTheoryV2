import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionCoefficientFamily
import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily

/-! # Native coefficient and theory interchange on whole diagrams -/

universe j hj b hb t ht v c
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section OriginalInterchange
variable {B : Type b} [Category.{hb} B] {T : Type t} [Category.{ht} T]
  (F : SHIGURE.SemanticChanges.CoefficientTheoryFamily.{b,t,hb,ht,v,c} B T)
  (J : Type j) [Category.{hj} J]

/-- Lift the original actual coefficient/theory or coefficient/context χ to complete arbitrary-J diagrams. -/
def nativeDiagramInterchange {R S : B} (b : R ⟶ S) {X Y : T} (f : X ⟶ Y) :
    diagramMeaningTransport J (F.theoryPullback R f) ⋙ diagramMeaningTransport J (F.coefficientChange b X) ≅
      diagramMeaningTransport J (F.coefficientChange b Y) ⋙ diagramMeaningTransport J (F.theoryPullback S f) :=
  diagramMeaningTransportIso J (F.interchange b f)

/-- Each actual diagram χ component is exactly the original native χ, retaining the original state at that vertex. -/
theorem nativeDiagramInterchange_component {R S : B} (b : R ⟶ S) {X Y : T} (f : X ⟶ Y)
    (D : Core (J ⥤ F.fiber R Y)) (i : J) :
    (((nativeDiagramInterchange F J b f).hom.app D).iso.hom.app i) =
      (F.interchange b f).hom.app (D.of.obj i) := rfl

/-- The actual coefficient-unit modification commutes with diagram χ at every original vertex. -/
theorem nativeDiagramInterchange_coefficientUnit (R : B) {X Y : T} (f : X ⟶ Y)
    (D : Core (J ⥤ F.fiber R Y)) (i : J) :
    (F.coefficientUnit R X).hom.app ((F.theoryPullback R f).obj (D.of.obj i)) =
      (((nativeDiagramInterchange F J (𝟙 R) f).hom.app D).iso.hom.app i) ≫
        (F.theoryPullback R f).map ((F.coefficientUnit R Y).hom.app (D.of.obj i)) := by
  rw [nativeDiagramInterchange_component]
  exact F.interchange_coefficientUnit R f (D.of.obj i)

/-- The actual coefficient compositor commutes with diagram χ, including the original transported intermediate state. -/
theorem nativeDiagramInterchange_coefficientComposition {R S U : B} (b : R ⟶ S) (c : S ⟶ U)
    {X Y : T} (f : X ⟶ Y) (D : Core (J ⥤ F.fiber R Y)) (i : J) :
    (F.coefficientComposition b c X).hom.app ((F.theoryPullback R f).obj (D.of.obj i)) ≫
        (((nativeDiagramInterchange F J (b ≫ c) f).hom.app D).iso.hom.app i) =
      (F.coefficientChange c X).map ((((nativeDiagramInterchange F J b f).hom.app D).iso.hom.app i)) ≫
        (((nativeDiagramInterchange F J c f).hom.app
          ((diagramMeaningTransport J (F.coefficientChange b Y)).obj D)).iso.hom.app i) ≫
          (F.theoryPullback U f).map ((F.coefficientComposition b c Y).hom.app (D.of.obj i)) := by
  simp only [nativeDiagramInterchange_component]
  exact F.interchange_coefficientComposition b c f (D.of.obj i)

/-- The native theory unit commutes with diagram χ at every original state. -/
theorem nativeDiagramInterchange_theoryUnit {R S : B} (b : R ⟶ S) (X : T)
    (D : Core (J ⥤ F.fiber R X)) (i : J) :
    (F.coefficientChange b X).map ((F.theoryUnit R X).hom.app (D.of.obj i)) ≫
        (((nativeDiagramInterchange F J b (𝟙 X)).hom.app D).iso.hom.app i) =
      (F.theoryUnit S X).hom.app ((F.coefficientChange b X).obj (D.of.obj i)) := by
  rw [nativeDiagramInterchange_component]
  exact F.interchange_theoryUnit b X (D.of.obj i)

/-- Both theory-composition χ components retain the original pullback state on all diagram vertices. -/
theorem nativeDiagramInterchange_theoryComposition {R S : B} (b : R ⟶ S)
    {X Y Z : T} (f : X ⟶ Y) (g : Y ⟶ Z) (D : Core (J ⥤ F.fiber R Z)) (i : J) :
    (F.coefficientChange b X).map ((F.theoryComposition R f g).hom.app (D.of.obj i)) ≫
        (((nativeDiagramInterchange F J b (f ≫ g)).hom.app D).iso.hom.app i) =
      (((nativeDiagramInterchange F J b f).hom.app
          ((diagramMeaningTransport J (F.theoryPullback R g)).obj D)).iso.hom.app i) ≫
        (F.theoryPullback S f).map ((((nativeDiagramInterchange F J b g).hom.app D).iso.hom.app i)) ≫
          (F.theoryComposition S f g).hom.app ((F.coefficientChange b Z).obj (D.of.obj i)) := by
  simp only [nativeDiagramInterchange_component]
  exact F.interchange_theoryComposition b f g (D.of.obj i)

end OriginalInterchange

end SHIGURE.ConstrainedChanges
