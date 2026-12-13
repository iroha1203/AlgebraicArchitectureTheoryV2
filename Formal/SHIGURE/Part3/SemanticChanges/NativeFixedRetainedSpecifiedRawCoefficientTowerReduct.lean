import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientReduct
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientTower

/-! # The native scalar tower on both fixed image data -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K) (i : J)

/-- Apply the reduct on the retained names to the two-stage scalar comparison to check the fixed
data square of Setting 7.1. -/
private abbrev localReduct (S : CommAlgCat.{u} k) :=
  fixedReduct (P := (U.val i).selected)
    (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
      (names i) (U.val i)) S

/-- The genuine native scalar tower compares both actual fixed image data
on every original model. -/
theorem originalCoefficientAt_tower_reduct {S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (X : FixedRetained.Models A U names R raw i) :
    let Xb := (originalCoefficientAt A U names R raw i b).obj X
    let Xbc := (FixedRetained.nativeCoefficientAt A U names S
      ((admissibleDataChange b).obj (complete R raw)) c i).obj Xb
    let Xdirect := (originalCoefficientAt A U names R raw i (b ≫ c)).obj X
    (localReduct A U names i T).map ((scalarTower (U.val i).selected b c).hom.app X.val) ≫
      eqToHom Xdirect.property =
      eqToHom Xbc.property ≫
        (FixedRetained.nativeDataCompositionAt A U names i b c (complete R raw)).hom :=
  FixedRetained.nativeCoefficientAt_tower_square A U names i b c (complete R raw)
    ((originalToCompletedAt A U names R raw i).obj X)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
