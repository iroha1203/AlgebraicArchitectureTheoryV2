import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationPullback
import Formal.SHIGURE.Part5.Transport.ModeSquare

/-!
# 構成14.4・定理14.5　有限局所自由多項式方式のテストでの再添字づけ

## Implementation notes

第7章のモデルを任意のテスト射で評価し、充満部分圏の包含で構造を読む。
大域切断だけでは基底変更後の演算や射の作用を検査できない。
構成14.4 の導出可能性から作った解釈は、必須 Law を忘れると第1章の
原始名の解釈と同じ構造を与える。そこでまずモデルの圏で名前による制限を
同定し、次に第7章の評価との交換を使う。座標や次数の一様な上界を要しない。
-/

open AlgebraicGeometry CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.PolynomialTest
open PolynomialRealizations (LocallyFreePolynomialModels)
open PolynomialRealizations.LocallyFreePolynomialModels

variable {S T : Theory.{u}} (n : SignatureNames S.signature T.signature)
  (derives : ∀ i, Nonempty (Derivation T (n.law (S.law i)).input (n.law (S.law i)).conclusion))

/-- 構成14.4 の底射の Law 条件から作る解釈について、モデルの射を含めて
原始名による制限を回収する。多項式方式への制限に先立つ `square` の補題。 -/
theorem pullback_restrict :
    (interpretation n derives).pullback ⋙ S.modelProperty.ι =
      T.modelProperty.ι ⋙ Exact.restrict n := by
  have obj (A : Model T) :
      ((interpretation n derives).pullback.obj A).obj = n.restrict A.obj :=
    n.toInterpretation_pullback_obj_restrict A
  refine restrict_eq n _ _ obj ?_
  intro A B f s x
  have h : (eqToHom (obj A)).onSort s x = x := eq_of_heq (Row.eq_apply (obj A) s x)
  exact heq_of_eq (congrArg (f.hom.onSort (n.onSort s)) h.symm)

variable {X : Scheme.{u}}

/-- 設定7.1 の多項式方式の署名で、各テスト上の原始評価を `Row.read` に渡す。 -/
def read (P : Theory.{u}) [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
    (W : Scheme.{u}) (q : W ⟶ X) : LocallyFreePolynomialModels X P ⥤ Structure P.signature :=
  evaluate W q ⋙ P.modelProperty.ι

variable [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- `Row.holds` に使う必須 Law は第7章のモデルが全テストで保証する。 -/
theorem read_holds (W : Scheme.{u}) (q : W ⟶ X) (A : LocallyFreePolynomialModels X T) :
    T.Holds ((read T W q).obj A) :=
  (A.toModel W q).property

/-- `read` の担体写像は、与えられた加群層の射をテストに引き戻して点に作用させる。 -/
theorem read_map_apply (W : Scheme.{u}) (q : W ⟶ X) {A B : LocallyFreePolynomialModels X T}
    (f : A ⟶ B) (s : T.signature.SortType) (x : ((read T W q).obj A).carrier s) :
    ((read T W q).map f).onSort s x = x ≫ (Scheme.Modules.pullback q).map (f.onSort s) :=
  Hom.toNativeModelHom_apply f W q s x

/-- 構成14.4・定理14.5 の `Row.square` 用の比較。任意の底射について、
有限局所自由モデルの引き戻しを各テストで読むと原始名の制限に一致する。 -/
theorem square (W : Scheme.{u}) (q : W ⟶ X) :
    interpretationPullbackFunctor (interpretation n derives) ⋙ read S W q =
      read T W q ⋙ Exact.restrict n := by
  have e := interpretationPullbackFunctor_evaluate (interpretation n derives) W q
  exact (congrArg (fun F => F ⋙ S.modelProperty.ι) e).trans
    (congrArg (fun F => evaluate (T := T) W q ⋙ F) (pullback_restrict n derives))

end SHIGURE.Transport.Exact.PolynomialTest
