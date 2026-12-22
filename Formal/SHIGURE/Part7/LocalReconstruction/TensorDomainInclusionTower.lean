import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainInclusionFunctors
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainLocalCoherence

/-! # Tensor comparisons for the two simultaneous Law families

## Implementation notes

The mode controls the single-map hypotheses. For Theorem 22.2a(1) the
binary comparison uses preservation of inclusions at the first map and
of partial domains at the composite. Both facts follow from the two
successive permissions, so the source and the target of each comparison
are functors on the original category of models. At an identity map
flatness is unconditional, so the mode test is immaterial there.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Inclusions

open CategoryTheory TensorRealization TensorDomainStructure Extension

variable {k : Type u} [CommRing k] {σ : Signature.{u}} (P : Laws k σ) (m : Mode)
  (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
  [IsScalarTower k R S] (a : m = .flat → Module.Flat R S)

/-- The identity scalar change on the full Law subcategory. -/
def tensorUnit : tensor P m R R (fun _ => inferInstance) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (unitIso A.obj))
    (fun f => ObjectProperty.hom_ext _ (unit_natural f.hom))

/-- The unit of scalar change on primitive tables. -/
def tablesUnit : tables P m R R (fun _ => inferInstance) ≅ 𝟭 _ :=
  ReadingTransport.unit (modelIso P m R) (tensorUnit P m R)

/-- Both reconstruction functors preserve this unit. -/
theorem unit_squares :
    HEq (Functor.isoWhiskerLeft (reading P m R) (tablesUnit P m R))
      (Functor.isoWhiskerRight (tensorUnit P m R) (reading P m R)) ∧
    HEq (Functor.isoWhiskerRight (tablesUnit P m R) (assembly P m R))
      (Functor.isoWhiskerLeft (assembly P m R) (tensorUnit P m R)) :=
  ⟨ReadingTransport.reading_compare (modelIso P m R) (modelIso P m R)
      (tensorUnit P m R) rfl (ReadingTransport.transport_id (modelIso P m R)).symm,
    ReadingTransport.assembly_compare (modelIso P m R) (modelIso P m R)
      (tensorUnit P m R) rfl (ReadingTransport.transport_id (modelIso P m R)).symm⟩

variable (T : Type u) [CommRing T] [Algebra k T] [Algebra R T] [Algebra S T]
  [IsScalarTower R S T] [IsScalarTower k R T] [IsScalarTower k S T]
  (b : m = .flat → Module.Flat S T)

/-- Compare successive tensor changes of the original diagrams. -/
def tensorTower :
    tensor P m R S a ⋙ tensor P m S T b ≅ tensor P m R T (composite a b) :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (towerIso S T
    (keeps P m R S a A.property) (keeps P m R T (composite a b) A.property).2))
    (fun {A B} f => ObjectProperty.hom_ext _ (tower_natural S T
      (keeps P m R S a A.property) (keeps P m R T (composite a b) A.property).2
      (keeps P m R S a B.property) (keeps P m R T (composite a b) B.property).2 f.hom))

/-- The same comparison on local membership and operation tables. -/
def tablesTower :
    tables P m R S a ⋙ tables P m S T b ≅ tables P m R T (composite a b) :=
  ReadingTransport.composition (modelIso P m R) (modelIso P m S) (modelIso P m T)
    (F := tensor P m R S a) (G := tensor P m S T b) (tensorTower P m R S a T b)

/-- Both reconstruction functors preserve composition of changes. -/
theorem tower_squares :
    HEq (Functor.isoWhiskerLeft (reading P m R) (tablesTower P m R S a T b))
      (Functor.isoWhiskerRight (tensorTower P m R S a T b) (reading P m T)) ∧
    HEq (Functor.isoWhiskerRight (tablesTower P m R S a T b) (assembly P m T))
      (Functor.isoWhiskerLeft (assembly P m R) (tensorTower P m R S a T b)) :=
  ⟨ReadingTransport.reading_composition (modelIso P m R) (modelIso P m S) (modelIso P m T)
      (F := tensor P m R S a) (G := tensor P m S T b) (tensorTower P m R S a T b),
    ReadingTransport.assembly_composition (modelIso P m R) (modelIso P m S) (modelIso P m T)
      (F := tensor P m R S a) (G := tensor P m S T b) (tensorTower P m R S a T b)⟩

/-- An initial identity acts by extending the unit of the given table. -/
theorem first :
    (tablesTower P m R R (fun _ => inferInstance) S a).hom =
      Functor.whiskerRight (tablesUnit P m R).hom (tables P m R S a) ≫
        (Functor.leftUnitor (tables P m R S a)).hom :=
  (ReadingTransport.unit_first (modelIso P m R) (modelIso P m S) (F := tensor P m R S a)
    (tensorUnit P m R) (tensorTower P m R R (fun _ => inferInstance) S a)).mpr
      fun A => ObjectProperty.hom_ext _ (unit_first S (keeps P m R S a A.property).2)

/-- A final identity acts by the unit at the changed table. -/
theorem second :
    (tablesTower P m R S a S (fun _ => inferInstance)).hom =
      Functor.whiskerLeft (tables P m R S a) (tablesUnit P m S).hom ≫
        (Functor.rightUnitor (tables P m R S a)).hom :=
  (ReadingTransport.unit_second (modelIso P m R) (modelIso P m S) (F := tensor P m R S a)
    (tensorUnit P m S) (tensorTower P m R S a S (fun _ => inferInstance))).mpr
      fun A => ObjectProperty.hom_ext _ (unit_second S (keeps P m R S a A.property))

variable (U : Type u) [CommRing U] [Algebra k U] [Algebra R U] [Algebra S U] [Algebra T U]
  [IsScalarTower k R U] [IsScalarTower k S U] [IsScalarTower k T U]
  [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]
  (c : m = .flat → Module.Flat T U)

/-- In either mode, three successive maps yield a single coherent direct comparison. -/
theorem three :
    Functor.whiskerRight (tablesTower P m R S a T b).hom (tables P m T U c) ≫
        (tablesTower P m R T (composite a b) U c).hom =
      (Functor.associator (tables P m R S a) (tables P m S T b) (tables P m T U c)).hom ≫
        Functor.whiskerLeft (tables P m R S a) (tablesTower P m S T b U c).hom ≫
          (tablesTower P m R S a U (composite b c)).hom :=
  (ReadingTransport.tower_three (modelIso P m R) (modelIso P m S)
    (modelIso P m T) (modelIso P m U)
    (F := tensor P m R S a) (G := tensor P m S T b) (H := tensor P m T U c)
    (P := tensor P m R T (composite a b)) (Q := tensor P m S U (composite b c))
    (T := tensor P m R U (composite a (composite b c)))
    (tensorTower P m R S a T b) (tensorTower P m R T (composite a b) U c)
    (tensorTower P m S T b U c) (tensorTower P m R S a U (composite b c))).mpr
      fun A => ObjectProperty.hom_ext _ (tower_three S T U (keeps P m R S a A.property)
        (keeps P m R T (composite a b) A.property)
        (keeps P m R U (composite a (composite b c)) A.property).2)

end SHIGURE.Reconstruction.TensorDomains.Inclusions
