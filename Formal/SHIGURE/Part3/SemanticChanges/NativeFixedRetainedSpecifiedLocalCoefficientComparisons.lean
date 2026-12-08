import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedLocalAdmission
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedSpecifiedCoefficientCoherence

/-! # Scalar comparisons on the original retained specified fibers -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained.RawLocal

open CategoryTheory Opposite TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  {R : CommAlgCat.{u} k} (raw : TensorDomainStructure.Diagrams R K) (i : J)
  (witness : FixedRetained.Models A U names R raw i)

/-- The retained names read in the original shared presentation. -/
private abbrev selectedNames :=
  RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
    (names i) (U.val i)

/-- The original local datum with admission supplied by its witness model. -/
private abbrev admittedDatum :=
  admittedOfModel A U names R raw i witness

/-- The native unit compares the scalar image and original model in the native category. -/
def localCoefficientUnit :
    localCoefficientChange A U names (𝟙 R) raw i witness ⋙ Functor.Fiber.fiberInclusion ≅
      (Functor.Fiber.fiberInclusion :
        FixedRetained.Models A U names R raw i ⥤ Specified.Models (U.val i).selected R) :=
  Functor.isoWhiskerLeft Functor.Fiber.fiberInclusion (scalarUnit (U.val i).selected R)

/-- The native unit induces the unit of the actual fixed local diagram. -/
theorem localCoefficientUnit_reduct (X : FixedRetained.Models A U names R raw i) :
    (fixedReduct (P := (U.val i).selected) (selectedNames A U names i) R).map
        ((localCoefficientUnit A U names raw i witness).hom.app X) ≫ eqToHom X.property =
      eqToHom (((localCoefficientChange A U names (𝟙 R) raw i witness).obj X).property) ≫
        (admissibleDataUnit R (admittedDatum A U names raw i witness)).hom.hom := by
  let n := selectedNames A U names i
  let d := admittedDatum A U names raw i witness
  have square := congrArg (fun f => f.hom)
    (fixed_coefficient_unit_reduct_square n R d (ofOriginalFixed n R d X))
  simpa only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom] using square

section Tower

variable {S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)

/-- The second stage acts on the actual scalar image of the original fixed local diagram. -/
private abbrev localCoefficientSecond :=
  originalFixedCoefficientChange (P := (U.val i).selected) (selectedNames A U names i) c
    ((admissibleDataChange b).obj (admittedDatum A U names raw i witness))

/-- The native tower compares both routes on every original model and map. -/
def localCoefficientComposition :
    localCoefficientChange A U names b raw i witness ⋙
        localCoefficientSecond A U names raw i witness b c ⋙ Functor.Fiber.fiberInclusion ≅
      localCoefficientChange A U names (b ≫ c) raw i witness ⋙ Functor.Fiber.fiberInclusion :=
  Functor.isoWhiskerLeft Functor.Fiber.fiberInclusion (scalarTower (U.val i).selected b c)

/-- The native tower induces the tower of the actual fixed local diagram. -/
theorem localCoefficientComposition_reduct (X : FixedRetained.Models A U names R raw i) :
    let Xb := (localCoefficientChange A U names b raw i witness).obj X
    let Xbc := (localCoefficientSecond A U names raw i witness b c).obj Xb
    let Xdirect := (localCoefficientChange A U names (b ≫ c) raw i witness).obj X
    (fixedReduct (P := (U.val i).selected) (selectedNames A U names i) T).map
        ((localCoefficientComposition A U names raw i witness b c).hom.app X) ≫
        eqToHom Xdirect.property =
      eqToHom Xbc.property ≫
        (admissibleDataComposition b c (admittedDatum A U names raw i witness)).hom.hom := by
  dsimp only
  let n := selectedNames A U names i
  let d := admittedDatum A U names raw i witness
  have square := congrArg (fun f => f.hom)
    (fixed_coefficient_tower_reduct_square n b c d (ofOriginalFixed n R d X))
  simpa only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom] using square

end Tower

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained.RawLocal
