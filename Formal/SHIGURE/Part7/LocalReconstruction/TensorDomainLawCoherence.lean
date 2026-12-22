import Formal.SHIGURE.Part7.LocalReconstruction.ReadingCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainEquationChange

/-! # Coherence of coefficient comparisons for models of specified equations

## Implementation notes

The presence of written tensor Laws in Theorem 22.2a(1) changes the
object predicates on both sides. Recover equality of arrows in each
full subcategory from equality on the submodule diagrams, and apply the
comparison theorem to the resulting functors on equation models. This
keeps the local associator and both unitors in the equation category.
An equality of natural transformations between the unrestricted functors
alone would have different sources and targets.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorRealization

variable {k L : Type u} [CommRing k] {σ : Signature.{u}} (laws : L → TensorLaw k σ)
  (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
  [IsScalarTower k R S]

/-- A first unit followed by a flat map of equation models acts by scalar extension of the unit. -/
theorem flatLaw_first [Module.Flat R S] :
    (flatLawTablesTower laws R R S).hom =
      Functor.whiskerRight (flatLawTablesUnit laws R).hom (flatLawTables laws R S) ≫
        (Functor.leftUnitor (flatLawTables laws R S)).hom :=
  (ReadingTransport.unit_first (Equations.modelIso laws R) (Equations.modelIso laws S)
    (F := flatLawChange R S laws) (flatLawUnit laws R) (flatLawTower laws R R S)).mpr
      fun A => ObjectProperty.hom_ext _ (unit_first S (flat S A.obj).2)

/-- The second unit acts at the changed table of equation models. -/
theorem flatLaw_second [Module.Flat R S] :
    (flatLawTablesTower laws R S S).hom =
      Functor.whiskerLeft (flatLawTables laws R S) (flatLawTablesUnit laws S).hom ≫
        (Functor.rightUnitor (flatLawTables laws R S)).hom :=
  (ReadingTransport.unit_second (Equations.modelIso laws R) (Equations.modelIso laws S)
    (F := flatLawChange R S laws) (flatLawUnit laws S) (flatLawTower laws R S S)).mpr
      fun A => ObjectProperty.hom_ext _ (unit_second S (flat S A.obj))

/-- Any map extends the unit at the original split equation table. -/
theorem splitLaw_first :
    (splitLawTablesTower laws R R S).hom =
      Functor.whiskerRight (splitLawTablesUnit laws R).hom (splitLawTables laws R S) ≫
        (Functor.leftUnitor (splitLawTables laws R S)).hom :=
  (ReadingTransport.unit_first (splitLawIso laws R) (splitLawIso laws S)
    (F := splitLawChange laws R S) (splitLawUnit laws R) (splitLawTower laws R R S)).mpr
      fun A => ObjectProperty.hom_ext _ (unit_first S (Split.keeps S A.property.1).2)

/-- The second split unit comparison retains all equation-model comparisons. -/
theorem splitLaw_second :
    (splitLawTablesTower laws R S S).hom =
      Functor.whiskerLeft (splitLawTables laws R S) (splitLawTablesUnit laws S).hom ≫
        (Functor.rightUnitor (splitLawTables laws R S)).hom :=
  (ReadingTransport.unit_second (splitLawIso laws R) (splitLawIso laws S)
    (F := splitLawChange laws R S) (splitLawUnit laws S) (splitLawTower laws R S S)).mpr
      fun A => ObjectProperty.hom_ext _ (unit_second S (Split.keeps S A.property.1))

variable (T U : Type u) [CommRing T] [CommRing U]
  [Algebra k T] [Algebra k U] [Algebra R T] [Algebra S T] [Algebra R U] [Algebra S U] [Algebra T U]
  [IsScalarTower k R T] [IsScalarTower k R U] [IsScalarTower k S T]
  [IsScalarTower k S U] [IsScalarTower k T U]
  [IsScalarTower R S T] [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]

/-- For three arbitrary coefficient maps, both bracketings of the split
comparison induce the same transformation on all split equation tables. -/
theorem splitLaw_three :
    Functor.whiskerRight (splitLawTablesTower laws R S T).hom (splitLawTables laws T U) ≫
        (splitLawTablesTower laws R T U).hom =
      (Functor.associator (splitLawTables laws R S) (splitLawTables laws S T)
        (splitLawTables laws T U)).hom ≫
        Functor.whiskerLeft (splitLawTables laws R S) (splitLawTablesTower laws S T U).hom ≫
          (splitLawTablesTower laws R S U).hom :=
  (ReadingTransport.tower_three (splitLawIso laws R) (splitLawIso laws S)
    (splitLawIso laws T) (splitLawIso laws U)
    (F := splitLawChange laws R S) (G := splitLawChange laws S T) (H := splitLawChange laws T U)
    (P := splitLawChange laws R T) (Q := splitLawChange laws S U) (T := splitLawChange laws R U)
    (splitLawTower laws R S T) (splitLawTower laws R T U)
    (splitLawTower laws S T U) (splitLawTower laws R S U)).mpr
      fun A => ObjectProperty.hom_ext _ (tower_three S T U (Split.keeps S A.property.1)
        (Split.keeps T A.property.1) (Split.keeps U A.property.1).2)

/-- For three flat coefficient maps the comparisons on local
equation models agree with their alternative bracketing. -/
theorem flatLaw_three [Module.Flat R S] [Module.Flat S T] [Module.Flat T U] :
    letI := Module.Flat.trans R S T
    letI := Module.Flat.trans S T U
    Functor.whiskerRight (flatLawTablesTower laws R S T).hom (flatLawTables laws T U) ≫
        (flatLawTablesTower laws R T U).hom =
      (Functor.associator (flatLawTables laws R S) (flatLawTables laws S T)
        (flatLawTables laws T U)).hom ≫
        Functor.whiskerLeft (flatLawTables laws R S) (flatLawTablesTower laws S T U).hom ≫
          (flatLawTablesTower laws R S U).hom := by
  letI := Module.Flat.trans R S T
  letI := Module.Flat.trans S T U
  letI := Module.Flat.trans R T U
  exact (ReadingTransport.tower_three (Equations.modelIso laws R) (Equations.modelIso laws S)
    (Equations.modelIso laws T) (Equations.modelIso laws U)
    (F := flatLawChange R S laws) (G := flatLawChange S T laws) (H := flatLawChange T U laws)
    (P := flatLawChange R T laws) (Q := flatLawChange S U laws) (T := flatLawChange R U laws)
    (flatLawTower laws R S T) (flatLawTower laws R T U)
    (flatLawTower laws S T U) (flatLawTower laws R S U)).mpr
      fun A => ObjectProperty.hom_ext _ (tower_three S T U (flat S A.obj)
        (flat T A.obj) (flat U A.obj).2)

end SHIGURE.Reconstruction.TensorDomains.Extension
