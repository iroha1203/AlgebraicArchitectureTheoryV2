import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedArrowComparisons

/-! # The original fixed Copying mixed interpretations and the actual change groupoid

## Implementation notes

The raw objects keep independent endpoint presentations. Pulling back the
actual change groupoid along evaluation gives composition on these
records, and the equivalence for each comparison recovers its independent
endpoint isomorphisms and their original commuting square.
-/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
  (names : SharedNames D U K)
  (data : SheafStructure K (Scheme.zariskiTopology.over R.unop))

/-- The actual groupoid of fixed changes retains every horizontal fixed arrow
and uses all actual invertible comparison squares. -/
abbrev FixedChanges := ChangeGroupoid (FixedTotal D names data)

/-- Evaluate an original raw object as the whole Arrow object of the fixed category. -/
abbrev fixedArrow (X : FixedRawChange D names data) : Arrow (FixedTotal D names data) :=
  fixedRawArrowCategoryEquiv D names data X

/-- The two independent endpoint comparisons use the original shared reduct
and the original pair of κ-squares at both native horizontal maps. -/
abbrev FixedRawVertical (X Y : FixedRawChange D names data) :=
  FixedNativeComparison (A := X.sourceObj) (B := X.targetObj) (A' := Y.sourceObj) (B' := Y.targetObj)
    (data := data) D names X.sourceModel.fixed X.targetModel.fixed
    Y.sourceModel.fixed Y.targetModel.fixed X.totalHom Y.totalHom

/-- Use the established fixed comparison equivalence at the four explicit
original total endpoints. -/
def fixedRawVerticalNativeIsoEquiv (X Y : FixedRawChange D names data) :
    FixedRawVertical D names data X Y ≃
      {e : Arrow.mk X.totalHom ≅ Arrow.mk Y.totalHom //
        AllEndpointsFixShared D names (TotalComparison.ofArrowIso e)} :=
  fixedNativeComparisonArrowIsoEquiv
    (A := X.sourceObj) (B := X.targetObj) (A' := Y.sourceObj) (B' := Y.targetObj)
    (data := data) D names X.sourceModel.fixed X.targetModel.fixed
    Y.sourceModel.fixed Y.targetModel.fixed X.totalHom Y.totalHom

/-- Applying the tested comparison correspondence recovers every comparison
of the actual fixed horizontal changes. -/
def fixedRawVerticalIsoEquiv (X Y : FixedRawChange D names data) :
    FixedRawVertical D names data X Y ≃ (fixedArrow D names data X ≅ fixedArrow D names data Y) :=
  (fixedRawVerticalNativeIsoEquiv D names data X Y).trans
    (fixedArrowIsoEquiv D names data (fixedArrow D names data X) (fixedArrow D names data Y)).symm

/-- Forgetting the fixed evidence restores the entire original native comparison. -/
theorem fixedRawVerticalIso_forget (X Y : FixedRawChange D names data)
    (e : FixedRawVertical D names data X Y) :
    (FixedTotal.forget D names data).mapArrow.mapIso (fixedRawVerticalIsoEquiv D names data X Y e) =
      ((fixedRawVerticalNativeIsoEquiv D names data X Y) e).val := by
  let classify := fixedArrowIsoEquiv D names data (fixedArrow D names data X) (fixedArrow D names data Y)
  exact congrArg Subtype.val (classify.apply_symm_apply (fixedRawVerticalNativeIsoEquiv D names data X Y e))

/-- The original syntactic records inherit identity, composition and inverse
from the whole comparisons of the actual fixed change groupoid. -/
abbrev FixedRawGroupoid :=
  InducedCategory (FixedChanges D names data)
    (fun X : FixedRawChange D names data => Core.mk (fixedArrow D names data X))

/-- Evaluation preserves the actual comparisons on the original records. -/
def fixedRawEvaluation : FixedRawGroupoid D names data ⥤ FixedChanges D names data :=
  inducedFunctor _

/-- Use the fixed arrow isomorphism correspondence to recover all vertical comparisons between two
evaluated presentations in Theorem 7.6. -/
private def fixedRawVerticalNativeHomEquiv (X Y : FixedRawGroupoid D names data) :
    FixedRawVertical D names data X Y ≃
      ((fixedRawEvaluation D names data).obj X ⟶ (fixedRawEvaluation D names data).obj Y) where
  toFun e := ⟨fixedRawVerticalIsoEquiv D names data X Y e⟩
  invFun e := (fixedRawVerticalIsoEquiv D names data X Y).symm e.iso
  left_inv := (fixedRawVerticalIsoEquiv D names data X Y).symm_apply_apply
  right_inv e := CoreHom.ext ((fixedRawVerticalIsoEquiv D names data X Y).apply_symm_apply e.iso)

/-- The arrows of the raw groupoid are all independent fixed comparison data. -/
def fixedRawComparisonEquiv (X Y : FixedRawGroupoid D names data) :
    FixedRawVertical D names data X Y ≃ (X ⟶ Y) :=
  (fixedRawVerticalNativeHomEquiv D names data X Y).trans
    (InducedCategory.homEquiv (F := fun Z : FixedRawChange D names data =>
      (Core.mk (fixedArrow D names data Z) : FixedChanges D names data))
      (X := X) (Y := Y)).symm

/-- Raw evaluation on the recovered comparison returns the whole native
fixed square classified above. -/
theorem fixedRawEvaluation_map_comparison (X Y : FixedRawGroupoid D names data)
    (e : FixedRawVertical D names data X Y) :
    ((fixedRawEvaluation D names data).map (fixedRawComparisonEquiv D names data X Y e)).iso =
      fixedRawVerticalIsoEquiv D names data X Y e := rfl

/-- For Theorem 7.6 with a fixed copying reduct, the induced groupoid gives full faithfulness and
`fixedRawArrowCategoryEquiv` provides a preimage for each change. -/
instance : (fixedRawEvaluation D names data).IsEquivalence where
  faithful := (fullyFaithfulInducedFunctor _).faithful
  full := (fullyFaithfulInducedFunctor _).full
  essSurj := Functor.essSurj_of_surj (by
    rintro ⟨A⟩
    let e := fixedRawArrowCategoryEquiv D names data
    exact ⟨e.symm A, congrArg Core.mk (e.apply_symm_apply A)⟩)

/-- Theorem 7.6 on the real fixed Copying semantics, with arbitrary original
allowed interpretations and every original horizontal state map. -/
def fixedRawEquivalence : FixedRawGroupoid D names data ≌ FixedChanges D names data :=
  (fixedRawEvaluation D names data).asEquivalence

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
