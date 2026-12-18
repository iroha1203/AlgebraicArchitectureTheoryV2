import Formal.SHIGURE.Part3.SemanticChanges.TensorTheorySemantics
import Formal.SHIGURE.Part2.Tensor.UniversalTerms
import Formal.SHIGURE.Part5.Transport.ObservedInterchange

/-!
# 定理14.2　テンソル実現の評価事実

## Implementation notes

全域の項と量を第4章の nativeStructure で読み取る。関係と部分操作の
指定部分加群を持つ場合の所属と値グラフは TensorNamed で別に比較する。
第7章の Law を満たす対象と、その間のすべての射を観測に用いる。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport
open TensorRealization SemanticChanges SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k]

/-- 原始演算と量を保つ線形写像は元の項の構造も保つ。 -/
def tensorState {S : Signature.{u}} {A B : TensorStructure k S} (f : A ⟶ B) :
    StructureMap (TensorTerm.nativeStructure A) (TensorTerm.nativeStructure B) where
  onSort s := f.onSort s
  total_comm a x := f.preservesTotal a (fun i => x.get i.2)
  quantity_comm q x := f.preservesQuantity q (fun i => x.get i.2)
  relation_mem _ _ h := False.elim h
  partial_mem _ _ h := False.elim h
  partial_comm _ x := False.elim x.property

/-- テンソル Law のモデルから読み取る第1章の全域の評価構造。 -/
def tensorRead (P : TensorTheory.Presentation k) (A : CommAlgCat.{u} k) :
    SemanticChanges.TensorTheory.Models P A ⥤ Structure P.signature where
  obj M := TensorTerm.nativeStructure M.obj
  map f := tensorState f.hom
  map_id _ := StructureMap.ext (fun _ _ => rfl)
  map_comp _ _ := StructureMap.ext (fun _ _ => rfl)

/-- 単位・二段階合成と整合する第7章のテンソル実現。 -/
abbrev tensorFamily (k : Type u) [CommRing k] :
    CoefficientTheoryFamily (CommAlgCat.{u} k) (TensorTheory.Presentation k) :=
  (tensorRows k).assemble tensorUnitNatural tensorCompNatural

/-- Law モデルの係数変更と引き戻しの比較に、指定された入力と値を渡す。 -/
theorem tensor_atoms {P Q : TensorTheory.Presentation k} (i : TensorTheory.Interpretation P Q)
    {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    interchangeAtoms (tensorFamily k) f i.arrow (tensorRead P B) =
      Functor.isoWhiskerRight (eqToIso (model_coefficient_square i f))
        (tensorRead P B ⋙ evaluationAtoms P.signature) := by
  have h : (tensorFamily k).interchange f i.arrow = eqToIso (model_coefficient_square i f) :=
    (tensorRows k).readInterchange tensorUnitNatural tensorCompNatural f i.arrow
  exact congrArg (fun e => Functor.isoWhiskerRight e
    (tensorRead P B ⋙ evaluationAtoms P.signature)) h

end SHIGURE.Transport
