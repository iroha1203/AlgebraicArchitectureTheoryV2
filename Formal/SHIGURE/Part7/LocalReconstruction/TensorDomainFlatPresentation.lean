import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainPresentationCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainLocalCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainComparison

/-! # Successive quotients for flat maps in Theorem 22.2a(1)

## Implementation notes

All diagrams are allowed. The flatness required by the direct comparison
is obtained by composition from that of the successive coefficient maps.
Comparing with the construction on native diagrams identifies the induced
unit and composition under both reading and assembly.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension.FlatPresentation

open CategoryTheory PresentationCoherence

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (σ : Signature.{u})

/-- Compare the formal presentation with the native tensor functor on diagrams. -/
def native [Module.Flat R S] : presentedFlat R S σ ≅ flatChange R S σ :=
  ((flatChange R S σ).isoCopyObj (fun X => presented S X (flat S X).2)
    (fun X => (quotientIso S X (flat S X).2).symm)).symm

/-- Use the quotient by the module relations on every sort. -/
def change [Module.Flat R S] : Object R σ ⥤ Object S σ :=
  ReadingTransport.transport (Object.categoryIso R σ) (Object.categoryIso S σ) (presentedFlat R S σ)

/-- Both reconstructions respect the quotient functor, including its action on maps. -/
theorem squares [Module.Flat R S] :
    (Object.categoryIso R σ).hom.toFunctor ⋙ change R S σ =
      presentedFlat R S σ ⋙ (Object.categoryIso S σ).hom.toFunctor ∧
    change R S σ ⋙ (Object.categoryIso S σ).inv.toFunctor =
      (Object.categoryIso R σ).inv.toFunctor ⋙ presentedFlat R S σ :=
  ⟨ReadingTransport.reading (Object.categoryIso R σ) (Object.categoryIso S σ) _,
    ReadingTransport.assembly (Object.categoryIso R σ) (Object.categoryIso S σ) _⟩

/-- Identify the quotient at the identity coefficient map. -/
def unit : change R R σ ≅ 𝟭 _ :=
  inducedUnit (flatComparison R R σ) (flatTablesUnit R σ)

/-- Comparing presentations at the identity agrees with the unit. -/
theorem unit_square :
    unit R σ = flatComparison R R σ ≪≫ flatTablesUnit R σ :=
  inducedUnit_square _ _

/-- This is also the transport of the quotient unit on native diagrams. -/
theorem unit_transport :
    ReadingTransport.unit (Object.categoryIso R σ) (inducedUnit (native R R σ) (flatUnit R σ)) =
      unit R σ :=
  unit_induced (Object.categoryIso R σ) (native R R σ) (flatUnit R σ)

variable (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- The comparison from successive quotients to the direct quotient. -/
def tower [Module.Flat R S] [Module.Flat S T] :
    letI := Module.Flat.trans R S T
    change R S σ ⋙ change S T σ ≅ change R T σ := by
  letI := Module.Flat.trans R S T
  exact inducedTower (flatComparison R S σ) (flatComparison S T σ)
    (flatComparison R T σ) (flatTablesTower R S σ T)

/-- Either comparison with the direct tensor product gives the same isomorphism. -/
theorem tower_square [Module.Flat R S] [Module.Flat S T] :
    letI := Module.Flat.trans R S T
    tower R S σ T ≪≫ flatComparison R T σ =
      Functor.isoWhiskerRight (flatComparison R S σ) (change S T σ) ≪≫
        Functor.isoWhiskerLeft (flatTables R S σ) (flatComparison S T σ) ≪≫
          flatTablesTower R S σ T := by
  letI := Module.Flat.trans R S T
  exact inducedTower_square (flatComparison R S σ) (flatComparison S T σ)
    (flatComparison R T σ) (flatTablesTower R S σ T)

/-- The quotient tower is transported from the native quotient diagrams. -/
theorem tower_transport [Module.Flat R S] [Module.Flat S T] :
    letI := Module.Flat.trans R S T
    ReadingTransport.composition (Object.categoryIso R σ) (Object.categoryIso S σ) (Object.categoryIso T σ)
      (F := presentedFlat R S σ) (G := presentedFlat S T σ)
      (inducedTower (native R S σ) (native S T σ) (native R T σ) (flatTower R S σ T)) =
        tower R S σ T := by
  letI := Module.Flat.trans R S T
  exact composition_induced (Object.categoryIso R σ) (Object.categoryIso S σ) (Object.categoryIso T σ)
    (native R S σ) (native S T σ) (native R T σ) (flatTower R S σ T)

/-- The unit at the original coefficients is respected by the quotient map. -/
theorem unit_first [Module.Flat R S] :
    (tower R R σ S).hom =
      Functor.whiskerRight (unit R σ).hom (change R S σ) ≫
        (Functor.leftUnitor (change R S σ)).hom :=
  induced_first (flatComparison R R σ) (flatComparison R S σ) (flatTablesUnit R σ)
    (flatTablesTower R R σ S) (flat_first R S σ)

/-- The unit at the new coefficients acts on the changed table. -/
theorem unit_second [Module.Flat R S] :
    (tower R S σ S).hom =
      Functor.whiskerLeft (change R S σ) (unit S σ).hom ≫
        (Functor.rightUnitor (change R S σ)).hom :=
  induced_second (flatComparison R S σ) (flatComparison S S σ) (flatTablesUnit S σ)
    (flatTablesTower R S σ S) (flat_second R S σ)

variable (U : Type u) [CommRing U] [Algebra R U] [Algebra S U] [Algebra T U]
  [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]

/-- Removing either intermediate quotient first has the same effect. -/
theorem tower_three [Module.Flat R S] [Module.Flat S T] [Module.Flat T U] :
    letI := Module.Flat.trans R S T
    letI := Module.Flat.trans S T U
    Functor.whiskerRight (tower R S σ T).hom (change T U σ) ≫ (tower R T σ U).hom =
      (Functor.associator (change R S σ) (change S T σ) (change T U σ)).hom ≫
        Functor.whiskerLeft (change R S σ) (tower S T σ U).hom ≫ (tower R S σ U).hom := by
  letI := Module.Flat.trans R S T
  letI := Module.Flat.trans S T U
  letI := Module.Flat.trans R T U
  exact induced_three (flatComparison R S σ) (flatComparison S T σ) (flatComparison T U σ)
    (flatComparison R T σ) (flatComparison S U σ) (flatComparison R U σ)
    (flatTablesTower R S σ T) (flatTablesTower R T σ U)
    (flatTablesTower S T σ U) (flatTablesTower R S σ U) (flat_three R S σ T U)

end SHIGURE.Reconstruction.TensorDomains.Extension.FlatPresentation
