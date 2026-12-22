import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainPresentationCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainLawCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainQuotientModels

/-! # Changes by generators on split tensor Law tables

## Implementation notes

For split inclusions, Theorem 22.2a(1) allows every coefficient map.
The functor `presentedSplitLaw` acts on the full subcategory of models
satisfying both splitting and the written equations. Choosing splittings
as extra structure would restrict the arrows. Using `splitLawComparison`
in that subcategory lets us compare all graph maps, with the same units
and composition maps as transport from `splitLawNative`.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorRealization PresentationCoherence

variable {k L : Type u} [CommRing k] {σ : Signature.{u}} (laws : L → TensorLaw k σ)
  (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
  [IsScalarTower k R S]

/-- The generator quotient on split equation tables along an arbitrary coefficient map. -/
def presentedSplitLawTables : SplitEquationTables laws R ⥤ SplitEquationTables laws S :=
  ReadingTransport.transport (splitLawIso laws R) (splitLawIso laws S)
    (presentedSplitLaw laws R S)

/-- Reading and assembly preserve the quotient of split models and its action on arrows. -/
theorem presented_split_law_squares :
    (splitLawIso laws R).hom.toFunctor ⋙ presentedSplitLawTables laws R S =
      presentedSplitLaw laws R S ⋙ (splitLawIso laws S).hom.toFunctor ∧
    presentedSplitLawTables laws R S ⋙ (splitLawIso laws S).inv.toFunctor =
      (splitLawIso laws R).inv.toFunctor ⋙ presentedSplitLaw laws R S :=
  ⟨ReadingTransport.reading (splitLawIso laws R) (splitLawIso laws S) _,
    ReadingTransport.assembly (splitLawIso laws R) (splitLawIso laws S) _⟩

/-- At the identity map the quotient recovers the original split equation table. -/
def presentedSplitLawTablesUnit : presentedSplitLawTables laws R R ≅ 𝟭 _ :=
  inducedUnit (splitLawComparison laws R R) (splitLawTablesUnit laws R)

/-- The quotient unit agrees with the tensor unit under the comparison. -/
theorem presented_split_law_unit_square :
    presentedSplitLawTablesUnit laws R =
      splitLawComparison laws R R ≪≫ splitLawTablesUnit laws R :=
  inducedUnit_square (splitLawComparison laws R R) (splitLawTablesUnit laws R)

/-- The quotient unit on split equation models gives the same unit after reconstruction. -/
theorem presented_split_law_unit_transport :
    ReadingTransport.unit (splitLawIso laws R)
      (inducedUnit (splitLawNative laws R R) (splitLawUnit laws R)) =
        presentedSplitLawTablesUnit laws R :=
  unit_induced (splitLawIso laws R) (splitLawNative laws R R) (splitLawUnit laws R)

variable (T : Type u) [CommRing T] [Algebra k T] [Algebra R T] [Algebra S T]
  [IsScalarTower R S T] [IsScalarTower k R T] [IsScalarTower k S T]

/-- Two extensions by generators reduce to one on all split equation tables. -/
def presentedSplitLawTablesTower :
    presentedSplitLawTables laws R S ⋙ presentedSplitLawTables laws S T ≅
      presentedSplitLawTables laws R T :=
  inducedTower (splitLawComparison laws R S) (splitLawComparison laws S T)
    (splitLawComparison laws R T) (splitLawTablesTower laws R S T)

/-- Both comparisons from iterated quotients to the direct tensor extension
agree as natural isomorphisms on split equation tables. -/
theorem presented_split_law_tower_square :
    presentedSplitLawTablesTower laws R S T ≪≫ splitLawComparison laws R T =
      Functor.isoWhiskerRight (splitLawComparison laws R S) (presentedSplitLawTables laws S T) ≪≫
        Functor.isoWhiskerLeft (splitLawTables laws R S) (splitLawComparison laws S T) ≪≫
          splitLawTablesTower laws R S T :=
  inducedTower_square (splitLawComparison laws R S) (splitLawComparison laws S T)
    (splitLawComparison laws R T) (splitLawTablesTower laws R S T)

/-- Comparing two quotient extensions on split models commutes with transport
through the intermediate category of equation tables. -/
theorem presented_split_law_tower_transport :
    ReadingTransport.composition (splitLawIso laws R) (splitLawIso laws S)
      (splitLawIso laws T) (F := presentedSplitLaw laws R S) (G := presentedSplitLaw laws S T)
      (inducedTower (splitLawNative laws R S) (splitLawNative laws S T) (splitLawNative laws R T)
        (splitLawTower laws R S T)) = presentedSplitLawTablesTower laws R S T :=
  composition_induced (splitLawIso laws R) (splitLawIso laws S)
    (splitLawIso laws T) (splitLawNative laws R S) (splitLawNative laws S T)
    (splitLawNative laws R T) (splitLawTower laws R S T)

/-- In Theorem 22.2a(1) each coefficient change on split models carries the
initial quotient unit to the comparison with an initial identity. -/
theorem presented_split_law_first :
    (presentedSplitLawTablesTower laws R R S).hom =
      Functor.whiskerRight (presentedSplitLawTablesUnit laws R).hom
        (presentedSplitLawTables laws R S) ≫
        (Functor.leftUnitor (presentedSplitLawTables laws R S)).hom :=
  induced_first (splitLawComparison laws R R) (splitLawComparison laws R S)
    (splitLawTablesUnit laws R) (splitLawTablesTower laws R R S) (splitLaw_first laws R S)

/-- The comparison with a final identity is the unit on the changed split table. -/
theorem presented_split_law_second :
    (presentedSplitLawTablesTower laws R S S).hom =
      Functor.whiskerLeft (presentedSplitLawTables laws R S)
        (presentedSplitLawTablesUnit laws S).hom ≫
        (Functor.rightUnitor (presentedSplitLawTables laws R S)).hom :=
  induced_second (splitLawComparison laws R S) (splitLawComparison laws S S)
    (splitLawTablesUnit laws S) (splitLawTablesTower laws R S S) (splitLaw_second laws R S)

variable (U : Type u) [CommRing U] [Algebra k U] [Algebra R U] [Algebra S U] [Algebra T U]
  [IsScalarTower k R U] [IsScalarTower k S U] [IsScalarTower k T U]
  [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]

/-- Theorem 22.2a(1) for three arbitrary coefficient maps. Both bracketings
of the quotient comparisons agree on all split tables of the specified equations. -/
theorem presented_split_law_three :
    Functor.whiskerRight (presentedSplitLawTablesTower laws R S T).hom
        (presentedSplitLawTables laws T U) ≫ (presentedSplitLawTablesTower laws R T U).hom =
      (Functor.associator (presentedSplitLawTables laws R S) (presentedSplitLawTables laws S T)
        (presentedSplitLawTables laws T U)).hom ≫
        Functor.whiskerLeft (presentedSplitLawTables laws R S)
          (presentedSplitLawTablesTower laws S T U).hom ≫
            (presentedSplitLawTablesTower laws R S U).hom :=
  induced_three (splitLawComparison laws R S) (splitLawComparison laws S T)
    (splitLawComparison laws T U) (splitLawComparison laws R T) (splitLawComparison laws S U)
    (splitLawComparison laws R U) (splitLawTablesTower laws R S T) (splitLawTablesTower laws R T U)
    (splitLawTablesTower laws S T U) (splitLawTablesTower laws R S U) (splitLaw_three laws R S T U)

end SHIGURE.Reconstruction.TensorDomains.Extension
