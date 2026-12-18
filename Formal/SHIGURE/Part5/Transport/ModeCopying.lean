import Formal.SHIGURE.Part5.Transport.CopyingComparison
import Formal.SHIGURE.Part5.Transport.ModeSquare

/-!
# 構成14.4・定理14.5　複製方式のテストでの再添字づけ

## Implementation notes

底射の Law 導出可能性から `Exact.interpretation` を作る。導出はモデルの
Law の保証に使い、基礎にある層の構造は原始名の翻訳だけで決まる。
そこで第7章の層の同定を切断に移し、各 sort の写像を比較する。
正の式の存在量化には局所的な解が許されるので、任意のテストの切断上で
全ての Law が成り立つことはこの比較に用いない。
-/

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.SemanticChanges
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.CopyingTest

variable {S T : Theory.{u}} (n : SignatureNames S.signature T.signature)
  (derives : ∀ i, Nonempty (Derivation T (n.law (S.law i)).input (n.law (S.law i)).conclusion))

/-- 構成14.4 の底射に沿う複製方式の引き戻しは、各相対テスト上で
原始名による制限と一致する。`Row.square` 用に、可逆性を仮定せず
局所分裂実現の全ての構造保存射を含む関手の等式を与える。 -/
theorem square (X : Scheme.{u}) (U : (Over X)ᵒᵖ) :
    CopyingTheory.pullback (interpretation (S := S) (T := T) n derives) X ⋙ sectionRead S U =
      sectionRead T U ⋙ Exact.restrict n := by
  have obj (A : CopyingTheory.Models T X) :
      ((CopyingTheory.pullback (interpretation (S := S) (T := T) n derives) X).obj A).obj.sections U =
        n.restrict (A.obj.sections U) := by
    change ((CopyingTheory.pullback (n.toInterpretation (T := T)) X).obj A).obj.sections U = _
    refine Eq.trans ?_ (Copying.restrictDeclarations_sections n A.obj U)
    exact congrArg (fun M => SheafStructure.sections M U) (CopyingTheory.named_pullback_reduct n A)
  refine restrict_eq n _ _ obj ?_
  intro A D f s x
  have h : (eqToHom (obj A)).onSort s x = x := eq_of_heq (Row.eq_apply (obj A) s x)
  exact heq_of_eq (congrArg (((sectionRead T U).map f).onSort (n.onSort s)) h.symm)

end SHIGURE.Transport.Exact.CopyingTest
