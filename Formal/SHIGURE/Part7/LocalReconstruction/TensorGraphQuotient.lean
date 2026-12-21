import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphTransport

/-! # Comparisons on the quotient presentations of the tables (Theorem 22.2a)

## Implementation notes

There are two coefficient functors on the local models. One uses tensor
products and the other uses formal sums modulo the three table relations.
We form the unit and the two-step comparison for the latter from the
natural presentation isomorphism and the comparisons in Chapter 7. In
this way both reading and assembly recover the specified comparison on
all components, including operations, quantities and written Laws.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction

open CategoryTheory SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] (P : Presentation k)
    {A B C : CommAlgCat.{u} k}

namespace PresentedExtension

/-- Cancel an identity change on the formal sums of the carrier. -/
def modelUnit (A : CommAlgCat.{u} k) : modelChange P (𝟙 A) ≅ 𝟭 _ :=
  modelChangeIso P (𝟙 A) ≪≫ modelScalarUnit P A

/-- The two successive formal-sum presentations are identified with
the direct one using the Chapter 7 tensor comparison. -/
def modelTower (f : A ⟶ B) (g : B ⟶ C) :
    modelChange P f ⋙ modelChange P g ≅ modelChange P (f ≫ g) :=
  Functor.isoWhiskerRight (modelChangeIso P f) (modelChange P g) ≪≫
    Functor.isoWhiskerLeft (coefficientChange P f) (modelChangeIso P g) ≪≫
      modelScalarTower P f g ≪≫ (modelChangeIso P (f ≫ g)).symm

/-- Replacing the presentations before or after composition gives
the same isomorphism to the direct tensor model. -/
theorem modelTower_comparison (f : A ⟶ B) (g : B ⟶ C) :
    modelTower P f g ≪≫ modelChangeIso P (f ≫ g) =
      Functor.isoWhiskerRight (modelChangeIso P f) (modelChange P g) ≪≫
        Functor.isoWhiskerLeft (coefficientChange P f) (modelChangeIso P g) ≪≫
          modelScalarTower P f g := by
  apply Iso.ext
  simp only [modelTower, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

end PresentedExtension

namespace TensorGraphs

/-- The unit for extension on the actual table generators and relations. -/
def quotientUnit (A : CommAlgCat.{u} k) : quotientChange P (𝟙 A) ≅ 𝟭 _ :=
  ReadingTransport.unit (modelIso P A) (PresentedExtension.modelUnit P A)

/-- On tables of formal sums the iterated comparison recovers a single change. -/
def quotientTower (f : A ⟶ B) (g : B ⟶ C) :
    quotientChange P f ⋙ quotientChange P g ≅ quotientChange P (f ≫ g) :=
  ReadingTransport.composition (modelIso P A) (modelIso P B) (modelIso P C)
    (F := PresentedExtension.modelChange P f) (G := PresentedExtension.modelChange P g)
    (PresentedExtension.modelTower P f g)

/-- Assembly carries the unit of the presented tables to the specified unit. -/
theorem quotientUnit_assembly (A : CommAlgCat.{u} k) :
    HEq (Functor.isoWhiskerRight (quotientUnit P A) (assembly P A))
      (Functor.isoWhiskerLeft (assembly P A) (PresentedExtension.modelUnit P A)) :=
  ReadingTransport.assembly_compare (modelIso P A) (modelIso P A)
    (PresentedExtension.modelUnit P A) rfl (ReadingTransport.transport_id (modelIso P A)).symm

/-- Reading carries the unit of the presented model to the table unit. -/
theorem quotientUnit_reading (A : CommAlgCat.{u} k) :
    HEq (Functor.isoWhiskerLeft (reading P A) (quotientUnit P A))
      (Functor.isoWhiskerRight (PresentedExtension.modelUnit P A) (reading P A)) :=
  ReadingTransport.reading_compare (modelIso P A) (modelIso P A)
    (PresentedExtension.modelUnit P A) rfl (ReadingTransport.transport_id (modelIso P A)).symm

/-- Assembly preserves the actual two-step comparison on formal sums. -/
theorem quotientTower_assembly (f : A ⟶ B) (g : B ⟶ C) :
    HEq (Functor.isoWhiskerRight (quotientTower P f g) (assembly P C))
      (Functor.isoWhiskerLeft (assembly P A) (PresentedExtension.modelTower P f g)) :=
  ReadingTransport.assembly_composition (modelIso P A) (modelIso P B) (modelIso P C)
    (F := PresentedExtension.modelChange P f) (G := PresentedExtension.modelChange P g)
    (PresentedExtension.modelTower P f g)

/-- Reading preserves the same comparison before assembly. -/
theorem quotientTower_reading (f : A ⟶ B) (g : B ⟶ C) :
    HEq (Functor.isoWhiskerLeft (reading P A) (quotientTower P f g))
      (Functor.isoWhiskerRight (PresentedExtension.modelTower P f g) (reading P C)) :=
  ReadingTransport.reading_composition (modelIso P A) (modelIso P B) (modelIso P C)
    (F := PresentedExtension.modelChange P f) (G := PresentedExtension.modelChange P g)
    (PresentedExtension.modelTower P f g)

end TensorGraphs

end SHIGURE.Reconstruction
