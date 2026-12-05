import Formal.SHIGURE.Part3.SemanticChanges.NamedStructureMapRestriction
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedModelReadback

/-! # Whole endpoint model arrows read from every actual mixed model arrow

Construction 7.5 compares both independent endpoint models. The original
typed-name restriction of an actual mixed structure map yields every
endpoint component, retaining all original model Laws and partial values.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Read the original whole source model arrow from every actual mixed model arrow. -/
def leftModelMap (f : P ⟶ Q) {C C' : Model (comparisonTheory P Q f)} (g : C ⟶ C') :
    comparisonLeftEndpoint f C ⟶ comparisonLeftEndpoint f C' :=
  ObjectProperty.homMk ((leftNames P Q f).val.restrictStructureMap g.hom)

/-- Read the independently interpreted whole target model arrow from every actual mixed model arrow. -/
def rightModelMap (f : P ⟶ Q) {C C' : Model (comparisonTheory P Q f)} (g : C ⟶ C') :
    comparisonRightEndpoint f C ⟶ comparisonRightEndpoint f C' :=
  ObjectProperty.homMk ((rightNames P Q f).val.restrictStructureMap g.hom)

/-- Source-map API: every original carrier component is the mixed arrow at the named source sort. -/
theorem leftModelMap_apply (f : P ⟶ Q) {C C' : Model (comparisonTheory P Q f)} (g : C ⟶ C')
    (s : P.theory.signature.SortType) (x : (comparisonLeftEndpoint f C).obj.carrier s) :
    (leftModelMap f g).hom.onSort s x = g.hom.onSort (leftSort P Q s) x :=
  SignatureNames.restrictStructureMap_apply (leftNames P Q f).val g.hom s x

/-- Target-map API: the independent target component is the original mixed-arrow value at its own named sort. -/
theorem rightModelMap_apply (f : P ⟶ Q) {C C' : Model (comparisonTheory P Q f)} (g : C ⟶ C')
    (s : Q.theory.signature.SortType) (x : (comparisonRightEndpoint f C).obj.carrier s) :
    (rightModelMap f g).hom.onSort s x = g.hom.onSort (rightSort P Q s) x :=
  SignatureNames.restrictStructureMap_apply (rightNames P Q f).val g.hom s x

/-- Source-map API: the complete identity model arrow is retained. -/
theorem leftModelMap_id (f : P ⟶ Q) (C : Model (comparisonTheory P Q f)) :
    leftModelMap f (𝟙 C) = 𝟙 (comparisonLeftEndpoint f C) := by
  apply Model.hom_ext
  intro s x
  simp only [leftModelMap_apply, Model.id_apply]

/-- Target-map API: the complete identity on the independent target model is retained. -/
theorem rightModelMap_id (f : P ⟶ Q) (C : Model (comparisonTheory P Q f)) :
    rightModelMap f (𝟙 C) = 𝟙 (comparisonRightEndpoint f C) := by
  apply Model.hom_ext
  intro s x
  simp only [rightModelMap_apply, Model.id_apply]

/-- Source-map API: every actual mixed-arrow composition gives the original endpoint composition. -/
theorem leftModelMap_comp (f : P ⟶ Q) {C C' C'' : Model (comparisonTheory P Q f)}
    (g : C ⟶ C') (h : C' ⟶ C'') : leftModelMap f (g ≫ h) = leftModelMap f g ≫ leftModelMap f h := by
  apply Model.hom_ext
  intro s x
  simp only [leftModelMap_apply, Model.comp_apply]

/-- Target-map API: composition is retained for the independent original target model arrows. -/
theorem rightModelMap_comp (f : P ⟶ Q) {C C' C'' : Model (comparisonTheory P Q f)}
    (g : C ⟶ C') (h : C' ⟶ C'') : rightModelMap f (g ≫ h) = rightModelMap f g ≫ rightModelMap f h := by
  apply Model.hom_ext
  intro s x
  simp only [rightModelMap_apply, Model.comp_apply]

end SHIGURE.SemanticChanges.LiteralMixed
