import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerve
import Formal.SHIGURE.Part3.SemanticChanges.OriginalTensorNativeCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeRowsEquality
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativePointedBase

/-! The original coefficient family with its actual fixed Law models. -/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u j jh

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TypedOriginal.FixedTheoryInclusions

open OriginalPartII

variable {J : Type j} [Category.{jh} J] {k : Type u} [CommRing k] {U : Specified.Presentation k}
variable (D : FixedTheoryInclusions J U)

/-- The specified common theory inclusion as a natural family of arrows
in the opposite theory category. -/
def coefficientInclusions :
    D.theory.op ⟶ (Functor.const Jᵒᵖ).obj (Opposite.op U) where
  app a := ((D.inclusion a.unop).arrow).op
  naturality {_ _} f := by
    apply Quiver.Hom.unop_inj
    simpa using D.triangle f.unop


/-- The fixed-model family ranges over the original coefficient maps and
their actual images or isomorphic choices of common Law model. -/
abbrev pointedCoefficientFamily :=
  (pointedReference (Specified.tensorRows k) (Opposite.op U)).family
    D.theory.op D.coefficientInclusions
    (pointedRowsUnit (Specified.tensorRows k) (Opposite.op U) Specified.tensorUnitNatural)
    (pointedRowsComp (Specified.tensorRows k) (Opposite.op U) (@Specified.tensorCompNatural _ _))

/-- Its row at each pointed coefficient is the canonical native action.
The only change is rewriting the quotient pullback with its representative. -/
theorem pointedCoefficientNativeRows
    (a : PointedBase (Specified.tensorRows k) (Opposite.op U)) :
    ReferenceSection.nativeRows D.theory.op D.coefficientInclusions (pointedRows (Specified.tensorRows k) (Opposite.op U)) a = D.nativePullbacks ((PointedBase.point (Specified.tensorRows k) (Opposite.op U) a).base) := by
  apply NativeTheoryPullbacks.ext_data
  · rfl
  · intro x y f
    exact heq_of_eq (Specified.nativeQuotientPullback_out (D.theory.map f) ((PointedBase.point (Specified.tensorRows k) (Opposite.op U) a).base)).symm
  · intro x
    rfl

/-- The primitive comparison mode of this coefficient family is exactly
the native six-equation mode after the certified row identification. -/
def pointedCoefficientMode (a : PointedBase (Specified.tensorRows k) (Opposite.op U)) :
    PrimitiveTheoryMode.{j,jh,u + 1,u} ((D.pointedCoefficientFamily).obj (.mk a)) := by
  let M := (PointedBase.point (Specified.tensorRows k) (Opposite.op U) a).fiber
  exact cast (congrArg (fun R : NativeTheoryPullbacks.{j,jh,u + 1,u,u + 1,u} J
      (Specified.Models U ((PointedBase.point (Specified.tensorRows k) (Opposite.op U) a).base)) => PrimitiveTheoryMode (R.semantics M))
    (D.pointedCoefficientNativeRows a).symm) (D.mode ((PointedBase.point (Specified.tensorRows k) (Opposite.op U) a).base) M)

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

end SHIGURE.SemanticChanges.TensorTheory.TypedOriginal.FixedTheoryInclusions
