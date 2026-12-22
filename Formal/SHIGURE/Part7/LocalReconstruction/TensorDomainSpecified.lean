import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorDomainFamily
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainModels
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainExtensionMaps
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingComparisons

/-! # Reconstruction of the specified-domain models in Chapter 7

## Implementation notes

The specified theory of Part 3 imposes universal injectivity on the
partial domains and allows relation submodules to change by their
images. At this interface test precisely those partial inclusions and
all the renamed written Laws. Requiring splittings here would strengthen
the Chapter 7 hypotheses. For a single flat map on an unrestricted
diagram, use the separate change construction of Theorem 22.2a(1).
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.SpecifiedTables

open CategoryTheory SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] (P : Specified.Presentation k)
  (R : CommAlgCat.{u} k)

/-- The primitive tests of Theorem 22.2a(1) for the Part 3 specified-domain mode.
The first group is tested on the inclusions of the actual partial graphs. -/
def conditions : ObjectProperty (Object R P.signature) := fun A =>
  (∀ p, ∀ (S : Type u) [CommRing S] [Algebra R S], (A.op p).domain.Admits S) ∧
  Equations.conditions (fun l => (P.totalTheory.law l).rename P.names) R A

/-- All graph comparisons among the tables that pass the two tests. -/
abbrev Models := (conditions P R).FullSubcategory

/-- The primitive tests on the reconstructed modules are exactly the Part 3 tests. -/
theorem conditions_iff (A : Object R P.signature) :
    conditions P R A ↔ Specified.modelProperty P R A.assemble :=
  and_congr (forall_congr' fun p => (A.op p).domain.universal_iff.symm)
    (Equations.conditions_iff (fun l => (P.totalTheory.law l).rename P.names) R A)

/-- Assembly acts on the full specified-domain model category. -/
def assembly : Models P R ⥤ Specified.Models P R :=
  ReadingFunctor.restrict (A := Object.assembly R P.signature) (P := conditions P R)
    (Q := Specified.modelProperty P R) (conditions_iff P R)

/-- Both inverse functors on models of the actual specified presentation. -/
def modelIso : Cat.of (Specified.Models P R) ≅ Cat.of (Models P R) :=
  ReadingFunctor.restrictIso (A := Object.assembly R P.signature) (P := conditions P R)
    (Q := Specified.modelProperty P R) (conditions_iff P R) Object.read Object.assemble_read
    (Object.fullyFaithful R P.signature) Object.read_assemble

/-- Read the specified diagrams by the original component observations. -/
def reading : Specified.Models P R ⥤ Models P R := (modelIso P R).hom.toFunctor

/-- Every specified diagram is read by the same membership and value graphs. -/
theorem reading_obj (A : Specified.Models P R) :
    ((reading P R).obj A).obj = Object.read A.obj :=
  ReadingFunctor.restrictIso_hom_obj (A := Object.assembly R P.signature) (P := conditions P R)
    (Q := Specified.modelProperty P R) (conditions_iff P R) Object.read Object.assemble_read
    (Object.fullyFaithful R P.signature) Object.read_assemble A

/-- Every diagram arrow is assembled from its ordinary carrier comparison and tests. -/
theorem assembly_map {X Y : Models P R} (f : X ⟶ Y) :
    ((assembly P R).map f).hom = Object.homEquiv X.obj Y.obj f.hom := rfl

/-- Native models and all their diagram arrows return unchanged. -/
theorem reading_assembly : reading P R ⋙ assembly P R = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (modelIso P R).hom_inv_id

/-- Local models and their comparisons return unchanged as tables. -/
theorem assembly_reading : assembly P R ⋙ reading P R = 𝟭 _ :=
  ReadingFunctor.restrictIso_assembly_reading (A := Object.assembly R P.signature)
    (P := conditions P R) (Q := Specified.modelProperty P R) (conditions_iff P R)
    Object.read Object.assemble_read (Object.fullyFaithful R P.signature) Object.read_assemble

variable {R} {S T : CommAlgCat.{u} k}

/-- Change the local tables by the specified scalar functor of Chapter 7. -/
def change (f : R ⟶ S) : Models P R ⥤ Models P S :=
  ReadingTransport.transport (modelIso P R) (modelIso P S) (Specified.coefficientChange P f)

/-- This native change is the actual image construction on relation and value tables. -/
theorem change_obj (f : R ⟶ S) (A : Specified.Models P R) :
    letI := f.hom.toRingHom.toAlgebra
    Extension.change S A.obj (fun p => A.property.1 p S) =
      ((Specified.coefficientChange P f).obj A).obj := by
  letI := f.hom.toRingHom.toAlgebra
  exact Extension.change_eq S A.obj A.property.1

/-- All arrow maps, including the restricted maps between domains, also agree. -/
theorem change_map (f : R ⟶ S) {A B : Specified.Models P R} (g : A ⟶ B) :
    letI := f.hom.toRingHom.toAlgebra
    HEq (Extension.changeMap S (fun p => A.property.1 p S) (fun p => B.property.1 p S) g.hom)
      (((Specified.coefficientChange P f).map g).hom) := by
  letI := f.hom.toRingHom.toAlgebra
  exact Extension.changeMap_eq S A.property.1 B.property.1 g.hom

/-- Reading preserves each coefficient functor. -/
theorem change_reading (f : R ⟶ S) :
    reading P R ⋙ change P f = Specified.coefficientChange P f ⋙ reading P S :=
  ReadingTransport.reading (modelIso P R) (modelIso P S) _

/-- Assembly recovers the original coefficient functor. -/
theorem change_assembly (f : R ⟶ S) :
    change P f ⋙ assembly P S = assembly P R ⋙ Specified.coefficientChange P f :=
  ReadingTransport.assembly (modelIso P R) (modelIso P S) _

/-- The scalar unit from the coherent family in Chapter 7 on specified local tables. -/
def unit (A : CommAlgCat.{u} k) : change P (𝟙 A) ≅ 𝟭 _ :=
  ReadingTransport.unit (modelIso P A) (Specified.scalarUnit P A)

/-- The composition comparison on specified local tables. -/
def tower (f : R ⟶ S) (g : S ⟶ T) : change P f ⋙ change P g ≅ change P (f ≫ g) :=
  ReadingTransport.composition (modelIso P R) (modelIso P S) (modelIso P T)
    (F := Specified.coefficientChange P f) (G := Specified.coefficientChange P g)
    (Specified.scalarTower P f g)

/-- Reading preserves the specified unit in both directions. -/
theorem unit_reading (A : CommAlgCat.{u} k) :
    HEq (Functor.isoWhiskerLeft (reading P A) (unit P A))
      (Functor.isoWhiskerRight (Specified.scalarUnit P A) (reading P A)) :=
  ReadingTransport.reading_compare (modelIso P A) (modelIso P A)
    (Specified.scalarUnit P A) rfl (ReadingTransport.transport_id (modelIso P A)).symm

/-- Assembly preserves the specified unit in both directions. -/
theorem unit_assembly (A : CommAlgCat.{u} k) :
    HEq (Functor.isoWhiskerRight (unit P A) (assembly P A))
      (Functor.isoWhiskerLeft (assembly P A) (Specified.scalarUnit P A)) :=
  ReadingTransport.assembly_compare (modelIso P A) (modelIso P A)
    (Specified.scalarUnit P A) rfl (ReadingTransport.transport_id (modelIso P A)).symm

/-- Reading preserves the specified tower in both directions. -/
theorem tower_reading (f : R ⟶ S) (g : S ⟶ T) :
    HEq (Functor.isoWhiskerLeft (reading P R) (tower P f g))
      (Functor.isoWhiskerRight (Specified.scalarTower P f g) (reading P T)) :=
  ReadingTransport.reading_composition (modelIso P R) (modelIso P S) (modelIso P T)
    (F := Specified.coefficientChange P f) (G := Specified.coefficientChange P g)
    (Specified.scalarTower P f g)

/-- Assembly recovers the tower comparison in the original specified model category. -/
theorem tower_assembly (f : R ⟶ S) (g : S ⟶ T) :
    HEq (Functor.isoWhiskerRight (tower P f g) (assembly P T))
      (Functor.isoWhiskerLeft (assembly P R) (Specified.scalarTower P f g)) :=
  ReadingTransport.assembly_composition (modelIso P R) (modelIso P S) (modelIso P T)
    (F := Specified.coefficientChange P f) (G := Specified.coefficientChange P g)
    (Specified.scalarTower P f g)

end SHIGURE.Reconstruction.TensorDomains.SpecifiedTables
