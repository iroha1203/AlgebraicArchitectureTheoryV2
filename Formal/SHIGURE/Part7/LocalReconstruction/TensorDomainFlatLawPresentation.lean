import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainPresentationCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainLawCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainQuotientModels

/-! # Flat coefficient changes by generators on tensor Law tables

## Implementation notes

In Theorem 22.2a(1), flatness preserves the submodule inclusions used in
the equations. Transporting `presentedFlatLaw` keeps the quotient on every
carrier and the action on every graph map. Comparing carriers alone would
lose the squares for domains and partial values. We use `flatLawComparison`
in the category of equation tables and identify both induced comparisons
with transport from `flatLawNative`. Flatness of each composite follows
from flatness of the successive maps.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorRealization PresentationCoherence

variable {k L : Type u} [CommRing k] {σ : Signature.{u}} (laws : L → TensorLaw k σ)
  (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
  [IsScalarTower k R S] [Module.Flat R S]

/-- The generator quotient on all equation tables along a flat coefficient map. -/
def presentedFlatLawTables : Equations.Models laws R ⥤ Equations.Models laws S :=
  ReadingTransport.transport (Equations.modelIso laws R) (Equations.modelIso laws S)
    (presentedFlatLaw laws R S)

/-- Reading and assembly commute with the flat quotient on objects and arrows. -/
theorem presented_flat_law_squares :
    Equations.reading laws R ⋙ presentedFlatLawTables laws R S =
      presentedFlatLaw laws R S ⋙ Equations.reading laws S ∧
    presentedFlatLawTables laws R S ⋙ Equations.assembly laws S =
      Equations.assembly laws R ⋙ presentedFlatLaw laws R S :=
  ⟨ReadingTransport.reading (Equations.modelIso laws R) (Equations.modelIso laws S) _,
    ReadingTransport.assembly (Equations.modelIso laws R) (Equations.modelIso laws S) _⟩

/-- At the identity map the quotient recovers the original equation table. -/
def presentedFlatLawTablesUnit : presentedFlatLawTables laws R R ≅ 𝟭 _ :=
  inducedUnit (flatLawComparison laws R R) (flatLawTablesUnit laws R)

/-- The quotient unit agrees with the tensor unit under the comparison. -/
theorem presented_flat_law_unit_square :
    presentedFlatLawTablesUnit laws R =
      flatLawComparison laws R R ≪≫ flatLawTablesUnit laws R :=
  inducedUnit_square (flatLawComparison laws R R) (flatLawTablesUnit laws R)

/-- The quotient unit on equation models gives the same unit after reconstruction. -/
theorem presented_flat_law_unit_transport :
    ReadingTransport.unit (Equations.modelIso laws R)
      (inducedUnit (flatLawNative laws R R) (flatLawUnit laws R)) =
        presentedFlatLawTablesUnit laws R :=
  unit_induced (Equations.modelIso laws R) (flatLawNative laws R R) (flatLawUnit laws R)

variable (T : Type u) [CommRing T] [Algebra k T] [Algebra R T] [Algebra S T]
  [IsScalarTower R S T] [IsScalarTower k R T] [IsScalarTower k S T] [Module.Flat S T]

/-- Two flat extensions by generators reduce to one on all equation tables. -/
def presentedFlatLawTablesTower :
    letI := Module.Flat.trans R S T
    presentedFlatLawTables laws R S ⋙ presentedFlatLawTables laws S T ≅
      presentedFlatLawTables laws R T := by
  letI := Module.Flat.trans R S T
  exact inducedTower (flatLawComparison laws R S) (flatLawComparison laws S T)
    (flatLawComparison laws R T) (flatLawTablesTower laws R S T)

/-- Both comparisons from iterated quotients to the direct tensor extension
agree as natural isomorphisms of flat changes on equation tables. -/
theorem presented_flat_law_tower_square :
    letI := Module.Flat.trans R S T
    presentedFlatLawTablesTower laws R S T ≪≫ flatLawComparison laws R T =
      Functor.isoWhiskerRight (flatLawComparison laws R S) (presentedFlatLawTables laws S T) ≪≫
        Functor.isoWhiskerLeft (flatLawTables laws R S) (flatLawComparison laws S T) ≪≫
          flatLawTablesTower laws R S T := by
  letI := Module.Flat.trans R S T
  exact inducedTower_square (flatLawComparison laws R S) (flatLawComparison laws S T)
    (flatLawComparison laws R T) (flatLawTablesTower laws R S T)

/-- Comparing two flat quotient extensions on models commutes with transport
through the intermediate category of equation tables. -/
theorem presented_flat_law_tower_transport :
    letI := Module.Flat.trans R S T
    ReadingTransport.composition (Equations.modelIso laws R) (Equations.modelIso laws S)
      (Equations.modelIso laws T) (F := presentedFlatLaw laws R S) (G := presentedFlatLaw laws S T)
      (inducedTower (flatLawNative laws R S) (flatLawNative laws S T) (flatLawNative laws R T)
        (flatLawTower laws R S T)) = presentedFlatLawTablesTower laws R S T := by
  letI := Module.Flat.trans R S T
  exact composition_induced (Equations.modelIso laws R) (Equations.modelIso laws S)
    (Equations.modelIso laws T) (flatLawNative laws R S) (flatLawNative laws S T)
    (flatLawNative laws R T) (flatLawTower laws R S T)

/-- In Theorem 22.2a(1) a flat change carries the initial quotient unit to
the comparison with an initial identity. -/
theorem presented_flat_law_first :
    (presentedFlatLawTablesTower laws R R S).hom =
      Functor.whiskerRight (presentedFlatLawTablesUnit laws R).hom
        (presentedFlatLawTables laws R S) ≫
        (Functor.leftUnitor (presentedFlatLawTables laws R S)).hom :=
  induced_first (flatLawComparison laws R R) (flatLawComparison laws R S)
    (flatLawTablesUnit laws R) (flatLawTablesTower laws R R S) (flatLaw_first laws R S)

/-- The comparison with a final identity is the unit on the changed equation table. -/
theorem presented_flat_law_second :
    (presentedFlatLawTablesTower laws R S S).hom =
      Functor.whiskerLeft (presentedFlatLawTables laws R S)
        (presentedFlatLawTablesUnit laws S).hom ≫
        (Functor.rightUnitor (presentedFlatLawTables laws R S)).hom :=
  induced_second (flatLawComparison laws R S) (flatLawComparison laws S S)
    (flatLawTablesUnit laws S) (flatLawTablesTower laws R S S) (flatLaw_second laws R S)

variable (U : Type u) [CommRing U] [Algebra k U] [Algebra R U] [Algebra S U] [Algebra T U]
  [IsScalarTower k R U] [IsScalarTower k S U] [IsScalarTower k T U]
  [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U] [Module.Flat T U]

/-- Theorem 22.2a(1) for three successive flat maps. Both bracketings of
the quotient comparisons agree on all local models of the specified equations. -/
theorem presented_flat_law_three :
    letI := Module.Flat.trans R S T
    letI := Module.Flat.trans S T U
    Functor.whiskerRight (presentedFlatLawTablesTower laws R S T).hom
        (presentedFlatLawTables laws T U) ≫ (presentedFlatLawTablesTower laws R T U).hom =
      (Functor.associator (presentedFlatLawTables laws R S) (presentedFlatLawTables laws S T)
        (presentedFlatLawTables laws T U)).hom ≫
        Functor.whiskerLeft (presentedFlatLawTables laws R S)
          (presentedFlatLawTablesTower laws S T U).hom ≫
            (presentedFlatLawTablesTower laws R S U).hom := by
  letI := Module.Flat.trans R S T
  letI := Module.Flat.trans S T U
  letI := Module.Flat.trans R T U
  exact induced_three (flatLawComparison laws R S) (flatLawComparison laws S T)
    (flatLawComparison laws T U) (flatLawComparison laws R T) (flatLawComparison laws S U)
    (flatLawComparison laws R U) (flatLawTablesTower laws R S T) (flatLawTablesTower laws R T U)
    (flatLawTablesTower laws S T U) (flatLawTablesTower laws R S U) (flatLaw_three laws R S T U)

end SHIGURE.Reconstruction.TensorDomains.Extension
