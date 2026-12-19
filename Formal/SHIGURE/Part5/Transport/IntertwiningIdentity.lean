import Formal.SHIGURE.Part5.Transport.IntertwiningPins
import Formal.SHIGURE.Part5.Transport.ConstraintTest

/-!
# 構成14.10c　同一翻訳の恒等比較

## Implementation notes

比較行列を恒等とした場合を、Law のない同じシグネチャの理論で検査する。
共有名・固定名・保持値と辺は頂点での恒等作用から直接従う。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open PolynomialIndexedBasisReindex PolynomialIndexedMatrixComparisons
open PolynomialTotalTerminals PolynomialIndexedNativeComparisons
namespace Intertwining

variable (P : PolynomialDiagramSpec k)

/-- 翻訳を一つに固定した表示では、比較の項を恒等翻訳とする。 -/
def sameTerms : Terms (single P) where
  term _ _ := Interpretation.identity _
  represents _ _ := rfl

/-- 同じシグネチャで Law の添字を空にする。 -/
def freeTheory (T : Theory.{u}) : Theory.{u} := ⟨T.signature, PEmpty, PEmpty.elim⟩

/-- 恒等翻訳の演算と量の保存には、Law の判定を必要としない。 -/
theorem preserves_id {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : T.signature.SortType → ℕ} (A : NaturalStructure R T.signature m) :
    StructureLinearPreservesAll (Interpretation.identity T) A A (identityLinearStateFamily R m) := by
  letI : IsEmpty (freeTheory T).signature.Rel := ‹IsEmpty T.signature.Rel›
  letI : IsEmpty (freeTheory T).signature.Partial := ‹IsEmpty T.signature.Partial›
  let B : NaturalModel R (freeTheory T) m := ⟨A, by intro S _ _ l; exact PEmpty.elim l⟩
  exact (structureLinearPreservesAll_models_iff (Interpretation.identity (freeTheory T)) B B _).mpr
    (identityLinearStateFamily_preserves R B)

/-- すべての生記録における恒等比較の一方向。 -/
theorem forward_id (x : Raw (single P) R) :
    Forward (sameTerms P) x x (Label.identity (single P) R x.index) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro v
    refine ⟨identityLinearStateFamily R _,preserves_id (T := (theory _ x.index v).obj)
      (vertex x v),?_⟩
    intro K _ _ s a
    rw [act_id]
    rfl
  · intro e K _ _ p
    rw [act_id, act_id]
    rfl
  all_goals
    intro K _ _ v p
    rw [act_id]
    rfl

/-- 恒等比較を逆向きにしても全ての行列は恒等。 -/
theorem symm_id {D : Input k} (i : D.Index) :
    (Label.identity D R i).symm = Label.identity D R i := by
  exact (Label.trans_identity _).symm.trans (Label.symm_trans _)

/-- 恒等ラベルは未検査の記録上で比較になる。 -/
theorem matches_id (x : Raw (single P) R) :
    Matches (sameTerms P) x x (Label.identity (single P) R x.index) := by
  exact ⟨forward_id P x,by rw [symm_id]; exact forward_id P x⟩


end Intertwining
end SHIGURE.Transport.Constraint
