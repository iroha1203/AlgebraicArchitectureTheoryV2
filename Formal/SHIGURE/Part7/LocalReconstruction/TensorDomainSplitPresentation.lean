import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainPresentationCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainLocalCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainComparison

/-! # Successive quotients for split domain inclusions in Theorem 22.2a(1)

## Implementation notes

Here only the indicated domain inclusions must split. No splitting is
added to the tables and there is no flatness condition on any map.
Comparing with the construction on native diagrams identifies the induced
unit and composition under both reading and assembly.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension.SplitPresentation

open CategoryTheory PresentationCoherence

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (σ : Signature.{u})

/-- Use the quotient by the module relations on every sort. -/
def change : SplitTables R σ ⥤ SplitTables S σ :=
  ReadingTransport.transport (splitIso R σ) (splitIso S σ) (presentedSplit R S σ)

/-- Both reconstructions respect the quotient functor, including its action on maps. -/
theorem squares :
    (splitIso R σ).hom.toFunctor ⋙ change R S σ =
      presentedSplit R S σ ⋙ (splitIso S σ).hom.toFunctor ∧
    change R S σ ⋙ (splitIso S σ).inv.toFunctor =
      (splitIso R σ).inv.toFunctor ⋙ presentedSplit R S σ :=
  ⟨ReadingTransport.reading (splitIso R σ) (splitIso S σ) _,
    ReadingTransport.assembly (splitIso R σ) (splitIso S σ) _⟩

/-- Identify the quotient at the identity coefficient map. -/
def unit : change R R σ ≅ 𝟭 _ :=
  inducedUnit (splitComparison R R σ) (splitTablesUnit R σ)

/-- Comparing presentations at the identity agrees with the unit. -/
theorem unit_square :
    unit R σ = splitComparison R R σ ≪≫ splitTablesUnit R σ :=
  inducedUnit_square _ _

/-- This is also the transport of the quotient unit on native diagrams. -/
theorem unit_transport :
    ReadingTransport.unit (splitIso R σ) (inducedUnit (splitNative R R σ) (splitUnit R σ)) =
      unit R σ :=
  unit_induced (splitIso R σ) (splitNative R R σ) (splitUnit R σ)

variable (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- The comparison from successive quotients to the direct quotient. -/
def tower :
    change R S σ ⋙ change S T σ ≅ change R T σ := by
  exact inducedTower (splitComparison R S σ) (splitComparison S T σ)
    (splitComparison R T σ) (splitTablesTower R S σ T)

/-- Either comparison with the direct tensor product gives the same isomorphism. -/
theorem tower_square :
    tower R S σ T ≪≫ splitComparison R T σ =
      Functor.isoWhiskerRight (splitComparison R S σ) (change S T σ) ≪≫
        Functor.isoWhiskerLeft (splitTables R S σ) (splitComparison S T σ) ≪≫
          splitTablesTower R S σ T := by
  exact inducedTower_square (splitComparison R S σ) (splitComparison S T σ)
    (splitComparison R T σ) (splitTablesTower R S σ T)

/-- The quotient tower is transported from the native quotient diagrams. -/
theorem tower_transport :
    ReadingTransport.composition (splitIso R σ) (splitIso S σ) (splitIso T σ)
      (F := presentedSplit R S σ) (G := presentedSplit S T σ)
      (inducedTower (splitNative R S σ) (splitNative S T σ) (splitNative R T σ) (splitTower R S σ T)) =
        tower R S σ T := by
  exact composition_induced (splitIso R σ) (splitIso S σ) (splitIso T σ)
    (splitNative R S σ) (splitNative S T σ) (splitNative R T σ) (splitTower R S σ T)

/-- The unit at the original coefficients is respected by the quotient map. -/
theorem unit_first :
    (tower R R σ S).hom =
      Functor.whiskerRight (unit R σ).hom (change R S σ) ≫
        (Functor.leftUnitor (change R S σ)).hom :=
  induced_first (splitComparison R R σ) (splitComparison R S σ) (splitTablesUnit R σ)
    (splitTablesTower R R σ S) (split_first R S σ)

/-- The unit at the new coefficients acts on the changed table. -/
theorem unit_second :
    (tower R S σ S).hom =
      Functor.whiskerLeft (change R S σ) (unit S σ).hom ≫
        (Functor.rightUnitor (change R S σ)).hom :=
  induced_second (splitComparison R S σ) (splitComparison S S σ) (splitTablesUnit S σ)
    (splitTablesTower R S σ S) (split_second R S σ)

variable (U : Type u) [CommRing U] [Algebra R U] [Algebra S U] [Algebra T U]
  [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]

/-- Removing either intermediate quotient first has the same effect. -/
theorem tower_three :
    Functor.whiskerRight (tower R S σ T).hom (change T U σ) ≫ (tower R T σ U).hom =
      (Functor.associator (change R S σ) (change S T σ) (change T U σ)).hom ≫
        Functor.whiskerLeft (change R S σ) (tower S T σ U).hom ≫ (tower R S σ U).hom := by
  exact induced_three (splitComparison R S σ) (splitComparison S T σ) (splitComparison T U σ)
    (splitComparison R T σ) (splitComparison S U σ) (splitComparison R U σ)
    (splitTablesTower R S σ T) (splitTablesTower R T σ U)
    (splitTablesTower S T σ U) (splitTablesTower R S σ U) (split_three R S σ T U)

end SHIGURE.Reconstruction.TensorDomains.Extension.SplitPresentation
