import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCompletion

/-! # Read the common coefficient image at every original retained model -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  {R S : CommAlgCat.{u} k} (b : R ⟶ S) (raw : TensorDomainStructure.Diagrams R K)

/-- The one common coefficient diagram restricts to exactly the admissible
local scalar image from each original retained model. -/
theorem coefficientImage_retainedData (i : J) (X : FixedRetained.Models A U names R raw i) :
    RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
        (names i) (U.val i) S (coefficientImage R b raw) =
      ((admissibleDataChange b).obj (FixedRetained.RawLocal.admittedOfModel A U names R raw i X)).obj := by
  let P := RawShared.presentation (k := k) K
  let n := RetainedPointwise.Specified.sharedNames (K := P) (names i) (U.val i)
  let D := complete R raw
  let model : Specified.Models P R := ⟨D.obj, ⟨D.property, fun l => nomatch l⟩⟩
  have source : (admissibleFixedReduct (P := P) n R).obj model =
      FixedRetained.RawLocal.admittedOfModel A U names R raw i X :=
    ObjectProperty.FullSubcategory.ext (retainedData_complete_of_model R A U names raw i X)
  have square := Functor.congr_obj (admissibleFixedCoefficientSquare (P := P) n b) model
  exact (congrArg ObjectProperty.FullSubcategory.obj square).symm.trans
    (congrArg (fun d => ((admissibleDataChange b).obj d).obj) source)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
