import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCompletionRows
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientUnit

/-! # The original fixed data squares for scalar unit and composition -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory TensorRealization

/-- Postcompose a commuting reduct square with the final datum equality to align the fixed
coefficient unit in Setting 7.1. -/
private theorem reduct_square_postcompose {C : Type*} [Category C]
    {X Y a b d : C} (m : X ⟶ Y) (p : Y = b) (q : X = a) (unit : a ≅ b) (read : b = d)
    (commutes : m ≫ eqToHom p = eqToHom q ≫ unit.hom) :
    m ≫ eqToHom (p.trans read) = eqToHom q ≫ (unit ≪≫ eqToIso read).hom := by
  change m ≫ eqToHom (p.trans read) = eqToHom q ≫ (unit.hom ≫ eqToHom read)
  calc
    m ≫ eqToHom (p.trans read) = m ≫ (eqToHom p ≫ eqToHom read) :=
      congrArg (fun e => m ≫ e) (eqToHom_trans p read).symm
    _ = (m ≫ eqToHom p) ≫ eqToHom read := (Category.assoc _ _ _).symm
    _ = (eqToHom q ≫ unit.hom) ≫ eqToHom read :=
      congrArg (fun e => e ≫ eqToHom read) commutes
    _ = eqToHom q ≫ (unit.hom ≫ eqToHom read) := Category.assoc _ _ _

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K) (i : J)

/-- Restrict the supplied domain diagram to the names retained at one theory so the Setting 7.1 unit
compares local data. -/
private abbrev localData {S : CommAlgCat.{u} k} (D : TensorDomainStructure.Diagrams S K) :=
  RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
    (names i) (U.val i) S D

/-- Read the scalar unit through the reduct on the selected theory to check its action on the fixed
data of Setting 7.1. -/
private abbrev localReduct (S : CommAlgCat.{u} k) :=
  fixedReduct (P := (U.val i).selected)
    (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
      (names i) (U.val i)) S

/-- The original local coefficient action into the restriction of the one
common global coefficient image. -/
def originalCoefficientAt {S : CommAlgCat.{u} k} (b : R ⟶ S) :
    FixedRetained.Models A U names R raw i ⥤ FixedRetained.Models A U names S (coefficientImage R b raw) i :=
  originalToCompletedAt A U names R raw i ⋙ FixedRetained.nativeCoefficientAt A U names R (complete R raw) b i

/-- At an original model the actual unit compares the scalar-image data with
the original whole raw local datum. -/
def originalDataUnitAt (X : FixedRetained.Models A U names R raw i) :
    localData A U names i (coefficientImage R (𝟙 R) raw) ≅ localData A U names i raw :=
  FixedRetained.nativeDataUnitAt A U names i R (complete R raw) ≪≫
    eqToIso (retainedData_complete_of_model R A U names raw i X)

/-- The native model scalar unit induces the actual data unit on the original
strict fixed datum, after including both models in the native category. -/
theorem originalCoefficientAt_unit_reduct (X : FixedRetained.Models A U names R raw i) :
    (localReduct A U names i R).map ((scalarUnit (U.val i).selected R).hom.app X.val) ≫ eqToHom X.property =
      eqToHom (((originalCoefficientAt A U names R raw i (𝟙 R)).obj X).property) ≫
        (originalDataUnitAt A U names R raw i X).hom := by
  let Y := (originalToCompletedAt A U names R raw i).obj X
  exact reduct_square_postcompose
    ((localReduct A U names i R).map ((scalarUnit (U.val i).selected R).hom.app X.val))
    Y.property (((originalCoefficientAt A U names R raw i (𝟙 R)).obj X).property)
    (FixedRetained.nativeDataUnitAt A U names i R (complete R raw))
    (retainedData_complete_of_model R A U names raw i X)
    (FixedRetained.nativeCoefficientAt_unit_square A U names i R (complete R raw) Y)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
