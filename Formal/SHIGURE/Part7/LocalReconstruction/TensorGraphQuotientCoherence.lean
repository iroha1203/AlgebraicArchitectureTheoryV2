import Formal.SHIGURE.Part7.LocalReconstruction.PresentationCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphQuotient

/-! # Scalar coherence on formal sums of primitive generators (Theorem 22.2a)

## Implementation notes

The usual comparison is calculated on pure tensors, whereas the local
construction takes a quotient of formal sums at every step. The square
comparing these two presentations conjugates the three-stage law by the
direct comparison. Reflecting and then transporting the law through the
reading isomorphism gives a diagram on the actual tables, including their
operations and quantities. No bases are involved in the comparison.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.TensorGraphs

open CategoryTheory SemanticChanges.TensorTheory PresentedExtension

variable {k : Type u} [CommRing k] (P : Presentation k)
  {A B C D : CommAlgCat.{u} k}

/-- A formal sum of formal sums over the original ring may be collapsed first. -/
theorem quotientTower_leftUnit (f : A ⟶ B) :
    (quotientTower P (𝟙 A) f).hom =
      Functor.whiskerRight (quotientUnit P A).hom (quotientChange P f) ≫
        (Functor.leftUnitor (quotientChange P f)).hom := by
  apply (ReadingTransport.unit_first (modelIso P A) (modelIso P B)
    (F := modelChange P f) (modelUnit P A) (modelTower P (𝟙 A) f)).mpr
  exact PresentationCoherence.unit_first (modelChangeIso P (𝟙 A)) (modelChangeIso P f)
    (modelScalarUnit P A) (modelTower_comparison P (𝟙 A) f)
    ((ReadingTransport.unit_first (modelIso P A) (modelIso P B)
      (F := coefficientChange P f) (modelScalarUnit P A)
      (modelScalarTower P (𝟙 A) f)).mp (changeTower_leftUnit P f))

/-- Collapsing the last formal sum over its own ring is the target unit. -/
theorem quotientTower_rightUnit (f : A ⟶ B) :
    (quotientTower P f (𝟙 B)).hom =
      Functor.whiskerLeft (quotientChange P f) (quotientUnit P B).hom ≫
        (Functor.rightUnitor (quotientChange P f)).hom := by
  apply (ReadingTransport.unit_second (modelIso P A) (modelIso P B)
    (F := modelChange P f) (modelUnit P B) (modelTower P f (𝟙 B))).mpr
  exact PresentationCoherence.unit_second (modelChangeIso P f) (modelChangeIso P (𝟙 B))
    (modelScalarUnit P B) (modelTower_comparison P f (𝟙 B))
    ((ReadingTransport.unit_second (modelIso P A) (modelIso P B)
      (F := coefficientChange P f) (modelScalarUnit P B)
      (modelScalarTower P f (𝟙 B))).mp (changeTower_rightUnit P f))

/-- The two orders of collapsing three quotient extensions agree on all tables. -/
theorem quotientTower_assoc (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
    Functor.whiskerRight (quotientTower P f g).hom (quotientChange P h) ≫
        (quotientTower P (f ≫ g) h).hom =
      (Functor.associator (quotientChange P f) (quotientChange P g) (quotientChange P h)).hom ≫
        Functor.whiskerLeft (quotientChange P f) (quotientTower P g h).hom ≫
          (quotientTower P f (g ≫ h)).hom := by
  apply (ReadingTransport.tower_three (modelIso P A) (modelIso P B)
    (modelIso P C) (modelIso P D) (F := modelChange P f)
    (G := modelChange P g) (H := modelChange P h)
    (P := modelChange P (f ≫ g)) (Q := modelChange P (g ≫ h))
    (T := modelChange P ((f ≫ g) ≫ h))
    (modelTower P f g) (modelTower P (f ≫ g) h)
    (modelTower P g h) (modelTower P f (g ≫ h))).mpr
  exact PresentationCoherence.tower_three
    (modelChangeIso P f) (modelChangeIso P g) (modelChangeIso P h)
    (modelChangeIso P (f ≫ g)) (modelChangeIso P (g ≫ h))
    (modelChangeIso P ((f ≫ g) ≫ h))
    (modelTower_comparison P f g) (modelTower_comparison P (f ≫ g) h)
    (modelTower_comparison P g h) (modelTower_comparison P f (g ≫ h))
    ((ReadingTransport.tower_three (modelIso P A) (modelIso P B)
      (modelIso P C) (modelIso P D) (F := coefficientChange P f)
      (G := coefficientChange P g) (H := coefficientChange P h)
      (P := coefficientChange P (f ≫ g)) (Q := coefficientChange P (g ≫ h))
      (T := coefficientChange P ((f ≫ g) ≫ h))
      (modelScalarTower P f g) (modelScalarTower P (f ≫ g) h)
      (modelScalarTower P g h) (modelScalarTower P f (g ≫ h))).mp
      (changeTower_assoc P f g h))

end SHIGURE.Reconstruction.TensorGraphs
