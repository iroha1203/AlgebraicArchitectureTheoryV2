import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainFunctors
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingComparisons
import Mathlib.RingTheory.Flat.Stability

/-! # Unit and tower comparisons on tensor tables with domains

## Implementation notes

In Theorem 22.2a(1) flatness is a property of a coefficient map and
splitting is a property of each inclusion. They yield comparisons on
different categories. Transport the two pairs of natural isomorphisms
through their own reconstructions. This allows inverse comparisons and
arbitrary noninvertible graph maps to use the same functor equalities.
Requiring a chosen inverse to a domain comparison would restrict those maps.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorDomainStructure

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (σ : Signature.{u})

/-- The flat case of Theorem 22.2a(1) on all local submodule diagrams. -/
def flatTables [Module.Flat R S] : Object R σ ⥤ Object S σ :=
  ReadingTransport.transport (Object.categoryIso R σ) (Object.categoryIso S σ)
    (flatChange R S σ)

/-- When every indicated inclusion splits, any scalar map acts on the tables. -/
def splitTables : SplitTables R σ ⥤ SplitTables S σ :=
  ReadingTransport.transport (splitIso R σ) (splitIso S σ) (splitChange R S σ)

/-- Reading commutes with flat extension, including on every comparison graph. -/
theorem flat_reading [Module.Flat R S] :
    Object.reading R σ ⋙ flatTables R S σ = flatChange R S σ ⋙ Object.reading S σ :=
  ReadingTransport.reading (Object.categoryIso R σ) (Object.categoryIso S σ) _

/-- Assembly of the changed tables gives precisely the flat extension. -/
theorem flat_assembly [Module.Flat R S] :
    flatTables R S σ ⋙ Object.assembly S σ = Object.assembly R σ ⋙ flatChange R S σ :=
  ReadingTransport.assembly (Object.categoryIso R σ) (Object.categoryIso S σ) _

/-- Reading split diagrams commutes with arbitrary scalar change. -/
theorem split_reading :
    (splitIso R σ).hom.toFunctor ⋙ splitTables R S σ =
      splitChange R S σ ⋙ (splitIso S σ).hom.toFunctor :=
  ReadingTransport.reading (splitIso R σ) (splitIso S σ) _

/-- Assembly of split tables commutes with arbitrary scalar change. -/
theorem split_assembly :
    splitTables R S σ ⋙ (splitIso S σ).inv.toFunctor =
      (splitIso R σ).inv.toFunctor ⋙ splitChange R S σ :=
  ReadingTransport.assembly (splitIso R σ) (splitIso S σ) _

/-- Unit of the flat change on the full Part 2 category. -/
def flatUnit : flatChange R R σ ≅ 𝟭 _ :=
  NatIso.ofComponents unitIso (fun f => unit_natural f)

/-- Unit of the change restricted to split diagrams. -/
def splitUnit : splitChange R R σ ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (unitIso A.obj))
    (fun f => ObjectProperty.hom_ext _ (unit_natural f.hom))

/-- The unit acting on arbitrary tables. -/
def flatTablesUnit : flatTables R R σ ≅ 𝟭 _ :=
  ReadingTransport.unit (Object.categoryIso R σ) (flatUnit R σ)

/-- The unit acting on split tables. -/
def splitTablesUnit : splitTables R R σ ≅ 𝟭 _ :=
  ReadingTransport.unit (splitIso R σ) (splitUnit R σ)

/-- Reading the flat unit and its inverse gives exactly the local comparison. -/
theorem flatUnit_reading :
    HEq (Functor.isoWhiskerLeft (Object.reading R σ) (flatTablesUnit R σ))
      (Functor.isoWhiskerRight (flatUnit R σ) (Object.reading R σ)) :=
  ReadingTransport.reading_compare (Object.categoryIso R σ) (Object.categoryIso R σ)
    (flatUnit R σ) rfl (ReadingTransport.transport_id (Object.categoryIso R σ)).symm

/-- Assembly recovers both directions of the flat unit. -/
theorem flatUnit_assembly :
    HEq (Functor.isoWhiskerRight (flatTablesUnit R σ) (Object.assembly R σ))
      (Functor.isoWhiskerLeft (Object.assembly R σ) (flatUnit R σ)) :=
  ReadingTransport.assembly_compare (Object.categoryIso R σ) (Object.categoryIso R σ)
    (flatUnit R σ) rfl (ReadingTransport.transport_id (Object.categoryIso R σ)).symm

/-- Reading the unit for arbitrary changes on split diagrams. -/
theorem splitUnit_reading :
    HEq (Functor.isoWhiskerLeft (splitIso R σ).hom.toFunctor (splitTablesUnit R σ))
      (Functor.isoWhiskerRight (splitUnit R σ) (splitIso R σ).hom.toFunctor) :=
  ReadingTransport.reading_compare (splitIso R σ) (splitIso R σ)
    (splitUnit R σ) rfl (ReadingTransport.transport_id (splitIso R σ)).symm

/-- Both directions of the split unit survive assembly. -/
theorem splitUnit_assembly :
    HEq (Functor.isoWhiskerRight (splitTablesUnit R σ) (splitIso R σ).inv.toFunctor)
      (Functor.isoWhiskerLeft (splitIso R σ).inv.toFunctor (splitUnit R σ)) :=
  ReadingTransport.assembly_compare (splitIso R σ) (splitIso R σ)
    (splitUnit R σ) rfl (ReadingTransport.transport_id (splitIso R σ)).symm

variable (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- The composition isomorphism of split diagrams needs no flatness condition. -/
def splitTower :
    splitChange R S σ ⋙ splitChange S T σ ≅ splitChange R T σ :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _
    (towerIso S T (Split.keeps S A.property) (Split.keeps T A.property).2))
    (fun {A B} f => ObjectProperty.hom_ext _
      (tower_natural S T (Split.keeps S A.property) (Split.keeps T A.property).2
        (Split.keeps S B.property) (Split.keeps T B.property).2 f.hom))

/-- The corresponding local composition uses exactly the same underlying tensor maps. -/
def splitTablesTower : splitTables R S σ ⋙ splitTables S T σ ≅ splitTables R T σ :=
  ReadingTransport.composition (splitIso R σ) (splitIso S σ) (splitIso T σ)
    (F := splitChange R S σ) (G := splitChange S T σ) (splitTower R S σ T)

/-- Reading preserves the split composition comparison and its inverse. -/
theorem splitTower_reading :
    HEq (Functor.isoWhiskerLeft (splitIso R σ).hom.toFunctor (splitTablesTower R S σ T))
      (Functor.isoWhiskerRight (splitTower R S σ T) (splitIso T σ).hom.toFunctor) :=
  ReadingTransport.reading_composition (splitIso R σ) (splitIso S σ) (splitIso T σ)
    (F := splitChange R S σ) (G := splitChange S T σ) (splitTower R S σ T)

/-- Assembly recovers the composition comparison in the split mode. -/
theorem splitTower_assembly :
    HEq (Functor.isoWhiskerRight (splitTablesTower R S σ T) (splitIso T σ).inv.toFunctor)
      (Functor.isoWhiskerLeft (splitIso R σ).inv.toFunctor (splitTower R S σ T)) :=
  ReadingTransport.assembly_composition (splitIso R σ) (splitIso S σ) (splitIso T σ)
    (F := splitChange R S σ) (G := splitChange S T σ) (splitTower R S σ T)

variable [Module.Flat R S] [Module.Flat S T]

/-- Flatness of the composite follows from the two given flat changes. -/
def flatTower :
    letI := Module.Flat.trans R S T
    flatChange R S σ ⋙ flatChange S T σ ≅ flatChange R T σ := by
  letI := Module.Flat.trans R S T
  exact NatIso.ofComponents (fun A => towerIso S T (flat S A) (flat T A).2)
    (fun {A B} f => tower_natural S T (flat S A) (flat T A).2 (flat S B) (flat T B).2 f)

/-- Compose two flat changes on the local category of arbitrary diagrams. -/
def flatTablesTower :
    letI := Module.Flat.trans R S T
    flatTables R S σ ⋙ flatTables S T σ ≅ flatTables R T σ := by
  letI := Module.Flat.trans R S T
  exact ReadingTransport.composition (Object.categoryIso R σ) (Object.categoryIso S σ)
    (Object.categoryIso T σ) (F := flatChange R S σ) (G := flatChange S T σ)
    (flatTower R S σ T)

/-- Reading preserves both directions of the composition for flat changes. -/
theorem flatTower_reading :
    HEq (Functor.isoWhiskerLeft (Object.reading R σ) (flatTablesTower R S σ T))
      (Functor.isoWhiskerRight (flatTower R S σ T) (Object.reading T σ)) :=
  ReadingTransport.reading_composition (Object.categoryIso R σ) (Object.categoryIso S σ)
    (Object.categoryIso T σ) (F := flatChange R S σ) (G := flatChange S T σ)
    (flatTower R S σ T)

/-- Assembly recovers the composition comparison for flat changes. -/
theorem flatTower_assembly :
    HEq (Functor.isoWhiskerRight (flatTablesTower R S σ T) (Object.assembly T σ))
      (Functor.isoWhiskerLeft (Object.assembly R σ) (flatTower R S σ T)) :=
  ReadingTransport.assembly_composition (Object.categoryIso R σ) (Object.categoryIso S σ)
    (Object.categoryIso T σ) (F := flatChange R S σ) (G := flatChange S T σ)
    (flatTower R S σ T)

end SHIGURE.Reconstruction.TensorDomains.Extension
