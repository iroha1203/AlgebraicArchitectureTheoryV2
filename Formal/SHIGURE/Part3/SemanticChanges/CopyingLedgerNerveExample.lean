import Formal.SHIGURE.Part3.SemanticChanges.CopyingLedgerModelExamples
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveLowDegrees

/-! # 第7章定理7.7。例7.3の実際の集合モデル射を次数1に入れる -/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CopyingLedgerExamples
open CategoryTheory CopyingProjectionExamples

variable (R : Type u) [CommRing R]

/-- 定理7.7。零環を含む例7.3の全モデルで、次数1の辺は元の和写像である。 -/
theorem nativeArrow_nerve (lam mu : R) :
    changeNerveEdge ((changeNerveOneEquivalence (Model (theory OperationName.{u}))).inverse.obj
      (change _ (nativeArrow R lam mu))) 0 1 (by decide) = nativeArrow R lam mu :=
  changeNerveOneEquivalence_inverse_edge (nativeArrow R lam mu)

/-- 定理7.7。例7.3の非零環で次数1の射影は非可逆である。 -/
theorem nativeArrow_nerve_not_iso [Nontrivial R] (lam mu : R) :
    ¬ IsIso (changeNerveEdge ((changeNerveOneEquivalence (Model (theory OperationName.{u}))).inverse.obj
      (change _ (nativeArrow R lam mu))) 0 1 (by decide)) := by
  rw [nativeArrow_nerve]
  intro h
  apply nativeArrow_not_injective R lam mu
  have left : Function.LeftInverse ((inv (nativeArrow R lam mu)).hom.onSort .state)
      ((nativeArrow R lam mu).hom.onSort .state) := by
    intro x
    rw [← Model.comp_apply, IsIso.hom_inv_id, Model.id_apply]
  exact left.injective

end SHIGURE.SemanticChanges.CopyingLedgerExamples
