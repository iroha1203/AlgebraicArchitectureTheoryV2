import Formal.SHIGURE.Part7.LocalReconstruction.ReadingCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainTransport

/-! # Coherence on the local tensor diagrams of Theorem 22.2a(1)

## Implementation notes

The full scalar functors and their comparison isomorphisms were constructed
on two different categories of tables. Here the component equations on
the native tensor diagrams imply equations of local natural transformations
with their actual unitors and associator. In the flat case only the three
successive maps are assumed flat. In the split case even those assumptions
are unnecessary. Requiring universal injectivity before every flat change
would exclude diagrams covered by the theorem.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (σ : Signature.{u})

/-- A first unit followed by a flat map acts by scalar extension of the unit. -/
theorem flat_first [Module.Flat R S] :
    (flatTablesTower R R σ S).hom =
      Functor.whiskerRight (flatTablesUnit R σ).hom (flatTables R S σ) ≫
        (Functor.leftUnitor (flatTables R S σ)).hom :=
  (ReadingTransport.unit_first (Object.categoryIso R σ) (Object.categoryIso S σ)
    (F := flatChange R S σ) (flatUnit R σ) (flatTower R R σ S)).mpr
      fun A => unit_first S (flat S A).2

/-- The second unit acts at the changed table in the flat mode. -/
theorem flat_second [Module.Flat R S] :
    (flatTablesTower R S σ S).hom =
      Functor.whiskerLeft (flatTables R S σ) (flatTablesUnit S σ).hom ≫
        (Functor.rightUnitor (flatTables R S σ)).hom :=
  (ReadingTransport.unit_second (Object.categoryIso R σ) (Object.categoryIso S σ)
    (F := flatChange R S σ) (flatUnit S σ) (flatTower R S σ S)).mpr
      fun A => unit_second S (flat S A)

/-- In split mode any map extends the unit at the original table. -/
theorem split_first :
    (splitTablesTower R R σ S).hom =
      Functor.whiskerRight (splitTablesUnit R σ).hom (splitTables R S σ) ≫
        (Functor.leftUnitor (splitTables R S σ)).hom :=
  (ReadingTransport.unit_first (splitIso R σ) (splitIso S σ)
    (F := splitChange R S σ) (splitUnit R σ) (splitTower R R σ S)).mpr
      fun A => ObjectProperty.hom_ext _ (unit_first S (Split.keeps S A.property).2)

/-- The second split unit comparison retains the given submodule graphs. -/
theorem split_second :
    (splitTablesTower R S σ S).hom =
      Functor.whiskerLeft (splitTables R S σ) (splitTablesUnit S σ).hom ≫
        (Functor.rightUnitor (splitTables R S σ)).hom :=
  (ReadingTransport.unit_second (splitIso R σ) (splitIso S σ)
    (F := splitChange R S σ) (splitUnit S σ) (splitTower R S σ S)).mpr
      fun A => ObjectProperty.hom_ext _ (unit_second S (Split.keeps S A.property))

variable (T U : Type u) [CommRing T] [CommRing U]
  [Algebra R T] [Algebra S T] [Algebra R U] [Algebra S U] [Algebra T U]
  [IsScalarTower R S T] [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]

/-- For three arbitrary coefficient maps, both bracketings of the split
comparison induce the same transformation on the entire local category. -/
theorem split_three :
    Functor.whiskerRight (splitTablesTower R S σ T).hom (splitTables T U σ) ≫
        (splitTablesTower R T σ U).hom =
      (Functor.associator (splitTables R S σ) (splitTables S T σ) (splitTables T U σ)).hom ≫
        Functor.whiskerLeft (splitTables R S σ) (splitTablesTower S T σ U).hom ≫
          (splitTablesTower R S σ U).hom :=
  (ReadingTransport.tower_three (splitIso R σ) (splitIso S σ) (splitIso T σ) (splitIso U σ)
    (F := splitChange R S σ) (G := splitChange S T σ) (H := splitChange T U σ)
    (P := splitChange R T σ) (Q := splitChange S U σ) (T := splitChange R U σ)
    (splitTower R S σ T) (splitTower R T σ U) (splitTower S T σ U) (splitTower R S σ U)).mpr
      fun A => ObjectProperty.hom_ext _ (tower_three S T U (Split.keeps S A.property)
        (Split.keeps T A.property) (Split.keeps U A.property).2)

/-- For three flat coefficient maps the comparisons on arbitrary local
submodule diagrams agree with their alternative bracketing. -/
theorem flat_three [Module.Flat R S] [Module.Flat S T] [Module.Flat T U] :
    letI := Module.Flat.trans R S T
    letI := Module.Flat.trans S T U
    Functor.whiskerRight (flatTablesTower R S σ T).hom (flatTables T U σ) ≫
        (flatTablesTower R T σ U).hom =
      (Functor.associator (flatTables R S σ) (flatTables S T σ) (flatTables T U σ)).hom ≫
        Functor.whiskerLeft (flatTables R S σ) (flatTablesTower S T σ U).hom ≫
          (flatTablesTower R S σ U).hom := by
  letI := Module.Flat.trans R S T
  letI := Module.Flat.trans S T U
  letI := Module.Flat.trans R T U
  exact (ReadingTransport.tower_three (Object.categoryIso R σ) (Object.categoryIso S σ)
    (Object.categoryIso T σ) (Object.categoryIso U σ)
    (F := flatChange R S σ) (G := flatChange S T σ) (H := flatChange T U σ)
    (P := flatChange R T σ) (Q := flatChange S U σ) (T := flatChange R U σ)
    (flatTower R S σ T) (flatTower R T σ U) (flatTower S T σ U) (flatTower R S σ U)).mpr
      fun A => tower_three S T U (flat S A) (flat T A) (flat U A).2

end SHIGURE.Reconstruction.TensorDomains.Extension
