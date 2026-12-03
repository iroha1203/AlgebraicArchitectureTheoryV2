import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerve
import Formal.SHIGURE.Part3.SemanticChanges.CopyingNativeCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeRowsEquality
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativePointedBase

/-! The original coefficient family with its actual fixed Law models. -/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u j jh

noncomputable section

namespace SHIGURE.SemanticChanges.CopyingPrograms.FixedTheoryInclusions

open OriginalPartII

variable {J : Type j} [Category.{jh} J] {U : Theory.{u}}
variable (D : FixedTheoryInclusions J U)

/-- The specified common theory inclusion as a natural family of arrows
in the opposite theory category. -/
def coefficientInclusions :
    D.theory.op ⟶ (Functor.const Jᵒᵖ).obj (Opposite.op U) where
  app a := (Theory.ofInterpretation (D.inclusion a.unop)).op
  naturality {_ _} f := by
    apply Quiver.Hom.unop_inj
    simpa using D.triangle f.unop

private theorem nativePullback_out {E T : Theory.{u}} (f : E ⟶ T) (S : Scheme.{u}) :
    CopyingTheory.pullback f.out S = CopyingTheory.quotientPullback f S :=
  congrArg (fun p : E ⟶ T => CopyingTheory.quotientPullback p S) (Quotient.out_eq f)

/-- The fixed-model family ranges over the original coefficient maps and
their actual images or isomorphic choices of common Law model. -/
abbrev pointedCoefficientFamily :=
  (pointedReference CopyingTheory.copyingRows (Opposite.op U)).family
    D.theory.op D.coefficientInclusions
    (pointedRowsUnit CopyingTheory.copyingRows (Opposite.op U) CopyingTheory.copyingUnitNatural)
    (pointedRowsComp CopyingTheory.copyingRows (Opposite.op U) (@CopyingTheory.copyingCompNatural))

/-- Its row at each pointed coefficient is the canonical native action.
The only change is rewriting the quotient pullback with its representative. -/
theorem pointedCoefficientNativeRows
    (a : PointedBase CopyingTheory.copyingRows (Opposite.op U)) :
    ReferenceSection.nativeRows D.theory.op D.coefficientInclusions (pointedRows CopyingTheory.copyingRows (Opposite.op U)) a = D.nativePullbacks ((PointedBase.point CopyingTheory.copyingRows (Opposite.op U) a).base.unop) := by
  apply NativeTheoryPullbacks.ext_data
  · rfl
  · intro x y f
    exact heq_of_eq (nativePullback_out (D.theory.map f) ((PointedBase.point CopyingTheory.copyingRows (Opposite.op U) a).base.unop)).symm
  · intro x
    rfl

/-- The primitive comparison mode of this coefficient family is exactly
the native six-equation mode after the certified row identification. -/
def pointedCoefficientMode (a : PointedBase CopyingTheory.copyingRows (Opposite.op U)) :
    PrimitiveTheoryMode.{j,jh,u + 1,u + 1} ((D.pointedCoefficientFamily).obj (.mk a)) := by
  let M := (PointedBase.point CopyingTheory.copyingRows (Opposite.op U) a).fiber
  exact cast (congrArg (fun R : NativeTheoryPullbacks.{j,jh,u + 1,u + 1,u + 1,u + 1} J
      (CopyingTheory.Models U ((PointedBase.point CopyingTheory.copyingRows (Opposite.op U) a).base.unop)) => PrimitiveTheoryMode (R.semantics M))
    (D.pointedCoefficientNativeRows a).symm) (D.mode ((PointedBase.point CopyingTheory.copyingRows (Opposite.op U) a).base.unop) M)

/-- Pseudonatural readout of every original coefficient-indexed object and
every mixed comparison. The family maps are the referenced model functors. -/
def pointedCoefficientEvaluation :=
  (D.pointedCoefficientFamily).primitiveEvaluation D.pointedCoefficientMode

/-- The total nerve uses the same referenced family as primitive evaluation. -/
abbrev pointedCoefficientNerve (n : ℕ) := nerveFamily (D.pointedCoefficientFamily).totalFamily n

/-- The Segal equivalences form one pseudonatural transformation over the
same pointed family, with all face and degeneracy maps inherited from it. -/
theorem pointedCoefficientSegal (n : ℕ) (hn : 2 ≤ n) :
    let P := (D.pointedCoefficientFamily).totalFamily
    ∃ e : nerveFamily P n ⟶ gluedFamily P n,
      (∀ b, ((e.app (.mk b)).toFunctor).IsEquivalence) ∧
      (∀ b, Nonempty ((e.app (.mk b)).toFunctor ⋙ gluedTarget (P.obj (.mk b)) n ≅
        nerveLast (P.obj (.mk b)) n)) :=
  changeNerve_segal_pseudonatural (D.pointedCoefficientFamily).totalFamily n hn

end SHIGURE.SemanticChanges.CopyingPrograms.FixedTheoryInclusions
