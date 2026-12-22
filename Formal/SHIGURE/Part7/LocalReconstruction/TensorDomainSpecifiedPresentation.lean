import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainPresentationCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainQuotientModels
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainSpecifiedCoherence

/-! # Coherent quotient presentations for specified domains in Theorem 22.2a(1)

## Implementation notes

Chapter 7 tests injectivity of each partial-domain inclusion after every
coefficient change. Relations change by their images, so requiring split
relation inclusions would discard some of its models. We use the generator
quotient functor on this full category along each actual algebra morphism.

The local comparisons are induced by `quotientComparison` and the tensor
comparisons on tables. Applying `PresentationCoherence.unit_induced` and
`PresentationCoherence.composition_induced` to `quotientNative` identifies
them with the images under `ReadingTransport` of the native comparisons.
This retains both directions of the natural isomorphisms throughout.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.SpecifiedTables

open CategoryTheory SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] (P : Specified.Presentation k)
  {R S T U : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T)

/-- Extend specified tables by generators and relations along the given algebra map. -/
def quotientTables : Models P R ⥤ Models P S :=
  ReadingTransport.transport (modelIso P R) (modelIso P S) (quotientChange P f)

/-- Reading commutes with the generator quotient on every specified model and arrow. -/
theorem quotient_tables_reading :
    reading P R ⋙ quotientTables P f = quotientChange P f ⋙ reading P S :=
  ReadingTransport.reading (modelIso P R) (modelIso P S) (quotientChange P f)

/-- Assembly recovers the quotient functor on diagrams, including partial value maps. -/
theorem quotient_tables_assembly :
    quotientTables P f ⋙ assembly P S = assembly P R ⋙ quotientChange P f :=
  ReadingTransport.assembly (modelIso P R) (modelIso P S) (quotientChange P f)

/-- Identify the quotient at the identity of a coefficient algebra with the input table. -/
def quotientUnit (A : CommAlgCat.{u} k) : quotientTables P (𝟙 A) ≅ 𝟭 _ :=
  PresentationCoherence.inducedUnit (quotientComparison P (𝟙 A)) (unit P A)

/-- Collapse successive quotients along two coefficient maps to the direct quotient. -/
def quotientTower : quotientTables P f ⋙ quotientTables P g ≅ quotientTables P (f ≫ g) :=
  PresentationCoherence.inducedTower (quotientComparison P f) (quotientComparison P g)
    (quotientComparison P (f ≫ g)) (tower P f g)

/-- The quotient unit recovers the specified tensor unit under the presentation comparison. -/
theorem quotient_unit_square (A : CommAlgCat.{u} k) :
    quotientUnit P A = quotientComparison P (𝟙 A) ≪≫ unit P A :=
  PresentationCoherence.inducedUnit_square (quotientComparison P (𝟙 A)) (unit P A)

/-- Comparing to tensors before or after collapsing the tower gives the same natural
isomorphism to the direct tensor extension. -/
theorem quotient_tower_square :
    quotientTower P f g ≪≫ quotientComparison P (f ≫ g) =
      Functor.isoWhiskerRight (quotientComparison P f) (quotientTables P g) ≪≫
        Functor.isoWhiskerLeft (change P f) (quotientComparison P g) ≪≫ tower P f g :=
  PresentationCoherence.inducedTower_square (quotientComparison P f) (quotientComparison P g)
    (quotientComparison P (f ≫ g)) (tower P f g)

/-- Transporting the native quotient unit through reading and assembly gives the local unit. -/
theorem quotient_unit_transport (A : CommAlgCat.{u} k) :
    quotientUnit P A = ReadingTransport.unit (modelIso P A)
      (PresentationCoherence.inducedUnit (quotientNative P (𝟙 A)) (Specified.scalarUnit P A)) :=
  (PresentationCoherence.unit_induced (modelIso P A) (quotientNative P (𝟙 A))
    (Specified.scalarUnit P A)).symm

/-- The local tower of Theorem 22.2a(1) is the transport of the native quotient tower
along the same two Chapter 7 algebra maps. -/
theorem quotient_tower_transport :
    quotientTower P f g = ReadingTransport.composition (modelIso P R) (modelIso P S)
      (modelIso P T) (F := quotientChange P f) (G := quotientChange P g)
      (PresentationCoherence.inducedTower (quotientNative P f) (quotientNative P g)
        (quotientNative P (f ≫ g)) (Specified.scalarTower P f g)) :=
  (PresentationCoherence.composition_induced (modelIso P R) (modelIso P S) (modelIso P T)
    (quotientNative P f) (quotientNative P g) (quotientNative P (f ≫ g))
    (Specified.scalarTower P f g)).symm

/-- For an initial identity the quotient tower acts by extension of the source unit. -/
theorem quotient_unit_first :
    (quotientTower P (𝟙 R) f).hom =
      Functor.whiskerRight (quotientUnit P R).hom (quotientTables P f) ≫
        (Functor.leftUnitor (quotientTables P f)).hom :=
  PresentationCoherence.induced_first (quotientComparison P (𝟙 R)) (quotientComparison P f)
    (unit P R) (tower P (𝟙 R) f) (unit_first P f)

/-- For a final identity the quotient tower acts by the unit at the extended table. -/
theorem quotient_unit_second :
    (quotientTower P f (𝟙 S)).hom =
      Functor.whiskerLeft (quotientTables P f) (quotientUnit P S).hom ≫
        (Functor.rightUnitor (quotientTables P f)).hom :=
  PresentationCoherence.induced_second (quotientComparison P f) (quotientComparison P (𝟙 S))
    (unit P S) (tower P f (𝟙 S)) (unit_second P f)

/-- The two orders of collapsing three successive quotients agree as transformations
on all specified tables for any three composable algebra maps. -/
theorem quotient_tower_three (h : T ⟶ U) :
    Functor.whiskerRight (quotientTower P f g).hom (quotientTables P h) ≫
        (quotientTower P (f ≫ g) h).hom =
      (Functor.associator (quotientTables P f) (quotientTables P g) (quotientTables P h)).hom ≫
        Functor.whiskerLeft (quotientTables P f) (quotientTower P g h).hom ≫
          (quotientTower P f (g ≫ h)).hom :=
  PresentationCoherence.induced_three (quotientComparison P f) (quotientComparison P g)
    (quotientComparison P h) (quotientComparison P (f ≫ g)) (quotientComparison P (g ≫ h))
    (quotientComparison P (f ≫ g ≫ h)) (tower P f g) (tower P (f ≫ g) h)
    (tower P g h) (tower P f (g ≫ h)) (tower_three P f g h)

end SHIGURE.Reconstruction.TensorDomains.SpecifiedTables
