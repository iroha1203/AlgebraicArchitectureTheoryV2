import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainInclusionTower
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainPresentationCoherence

/-! # Quotient comparisons on simultaneous Law models in Theorem 22.2a(1)

## Implementation notes

All four binary comparisons used for three coefficient maps must take
place in the full category of tables satisfying the two kinds of Law.
Transport along the quotient comparisons constructs these maps there.
The native identities below let reading and assembly use precisely the
same pair of constructions.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Inclusions

open CategoryTheory PresentationCoherence

variable {k : Type u} [CommRing k] {σ : Signature.{u}} (P : Laws k σ) (m : Mode)
  (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
  [IsScalarTower k R S] (a : m = .flat → Module.Flat R S)

/-- The unit of the generator presentation. -/
def presentedUnit : presentedTables P m R R (fun _ => inferInstance) ≅ 𝟭 _ :=
  inducedUnit (comparison P m R R (fun _ => inferInstance)) (tablesUnit P m R)

/-- The natural quotient comparison preserves the unit. -/
theorem presented_unit_square :
    presentedUnit P m R = comparison P m R R (fun _ => inferInstance) ≪≫ tablesUnit P m R :=
  inducedUnit_square _ _

/-- Transporting the native quotient unit gives the same isomorphism. -/
theorem presented_unit_transport :
    ReadingTransport.unit (modelIso P m R)
      (inducedUnit (native P m R R (fun _ => inferInstance)) (tensorUnit P m R)) =
        presentedUnit P m R :=
  unit_induced (modelIso P m R) (native P m R R (fun _ => inferInstance)) (tensorUnit P m R)

variable (T : Type u) [CommRing T] [Algebra k T] [Algebra R T] [Algebra S T]
  [IsScalarTower R S T] [IsScalarTower k R T] [IsScalarTower k S T]
  (b : m = .flat → Module.Flat S T)

/-- Two successive quotient changes compared with the single quotient. -/
def presentedTower :
    presentedTables P m R S a ⋙ presentedTables P m S T b ≅
      presentedTables P m R T (composite a b) :=
  inducedTower (comparison P m R S a) (comparison P m S T b)
    (comparison P m R T (composite a b)) (tablesTower P m R S a T b)

/-- Both routes to the direct tensor tables give the same map. -/
theorem presented_tower_square :
    presentedTower P m R S a T b ≪≫ comparison P m R T (composite a b) =
      Functor.isoWhiskerRight (comparison P m R S a) (presentedTables P m S T b) ≪≫
        Functor.isoWhiskerLeft (tables P m R S a) (comparison P m S T b) ≪≫
          tablesTower P m R S a T b :=
  inducedTower_square _ _ _ _

/-- Reading and assembly compare the same quotient towers on the two categories. -/
theorem presented_tower_transport :
    ReadingTransport.composition (modelIso P m R) (modelIso P m S) (modelIso P m T)
      (F := quotient P m R S a) (G := quotient P m S T b)
      (inducedTower (native P m R S a) (native P m S T b) (native P m R T (composite a b))
        (tensorTower P m R S a T b)) = presentedTower P m R S a T b :=
  composition_induced (modelIso P m R) (modelIso P m S) (modelIso P m T)
    (native P m R S a) (native P m S T b) (native P m R T (composite a b))
    (tensorTower P m R S a T b)

/-- Extension of the quotient unit is the comparison at an initial identity. -/
theorem presented_first :
    (presentedTower P m R R (fun _ => inferInstance) S a).hom =
      Functor.whiskerRight (presentedUnit P m R).hom (presentedTables P m R S a) ≫
        (Functor.leftUnitor (presentedTables P m R S a)).hom :=
  induced_first (comparison P m R R (fun _ => inferInstance)) (comparison P m R S a)
    (tablesUnit P m R) (tablesTower P m R R (fun _ => inferInstance) S a) (first P m R S a)

/-- The quotient unit on the changed model accounts for a final identity. -/
theorem presented_second :
    (presentedTower P m R S a S (fun _ => inferInstance)).hom =
      Functor.whiskerLeft (presentedTables P m R S a) (presentedUnit P m S).hom ≫
        (Functor.rightUnitor (presentedTables P m R S a)).hom :=
  induced_second (comparison P m R S a) (comparison P m S S (fun _ => inferInstance))
    (tablesUnit P m S) (tablesTower P m R S a S (fun _ => inferInstance)) (second P m R S a)

variable (U : Type u) [CommRing U] [Algebra k U] [Algebra R U] [Algebra S U] [Algebra T U]
  [IsScalarTower k R U] [IsScalarTower k S U] [IsScalarTower k T U]
  [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]
  (c : m = .flat → Module.Flat T U)

/-- Three quotient changes reduce coherently under just the successive permissions. -/
theorem presented_three :
    Functor.whiskerRight (presentedTower P m R S a T b).hom (presentedTables P m T U c) ≫
        (presentedTower P m R T (composite a b) U c).hom =
      (Functor.associator (presentedTables P m R S a) (presentedTables P m S T b)
        (presentedTables P m T U c)).hom ≫
        Functor.whiskerLeft (presentedTables P m R S a) (presentedTower P m S T b U c).hom ≫
          (presentedTower P m R S a U (composite b c)).hom :=
  induced_three (comparison P m R S a) (comparison P m S T b) (comparison P m T U c)
    (comparison P m R T (composite a b)) (comparison P m S U (composite b c))
    (comparison P m R U (composite a (composite b c)))
    (tablesTower P m R S a T b) (tablesTower P m R T (composite a b) U c)
    (tablesTower P m S T b U c) (tablesTower P m R S a U (composite b c)) (three P m R S a T b U c)

end SHIGURE.Reconstruction.TensorDomains.Inclusions
