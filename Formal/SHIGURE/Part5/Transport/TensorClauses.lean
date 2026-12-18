import Formal.SHIGURE.Part5.Transport.TensorLocus
import Formal.SHIGURE.Part5.Transport.TensorNamed
import Mathlib.CategoryTheory.InducedCategory

/-!
# 定理14.2　式で指定された関係と定義域を備えた比較

## Implementation notes

全域のテンソル式の解釈に線形式を付け加える。左辺では各解部分加群を
係数拡大し、右辺では元の線形式の等号・連言・存在量化を変更後に計算する。
対象の添字には任意の族を許す。第4章の図式の圏から誘導した圏を使うことで、
その族の対象間の構造保存射すべてについて自然性を確認できる。
-/

open CategoryTheory
universe u v
noncomputable section
namespace SHIGURE.Transport
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {S T : Signature.{u}} (i : SemanticChanges.TensorTheory.Substitution k S T)

/-- 翻訳先の構造と、引き戻す各関係・定義域を指定した式および値写像。 -/
structure TensorClauses where
  /-- テンソル式の評価対象。 -/
  model : TensorStructure k T
  /-- 翻訳した関係の成立条件。 -/
  rel (r : S.Rel) : LinearDomain.Formula
    (ModuleCat.of k (InputTensor k (model.carrier ∘ i.onSort) (S.relInputs r)))
  /-- 翻訳した部分操作の定義条件。 -/
  dom (p : S.Partial) : LinearDomain.Formula
    (ModuleCat.of k (InputTensor k (model.carrier ∘ i.onSort) (S.partialArity p).inputs))
  /-- 部分操作は解部分加群の上で評価する。 -/
  value (p : S.Partial) : (dom p).solutions →ₗ[k] model.carrier (i.onSort (S.partialArity p).output)

namespace TensorClauses
variable {i} (a : TensorClauses i)

/-- 係数変更の前にすべての式を解釈した図式。 -/
def original : Diagrams k S where
  toTensorStructure := structurePullback i a.model
  rel r := (a.rel r).solutions
  dom p := (a.dom p).solutions
  partialValue := a.value

variable (R : Type u) [CommRing R] [Algebra k R]
  (hd : ∀ p, (a.dom p).Compatible R)
  (hm : ∀ p, Function.Injective ((a.dom p).solutions.subtype.baseChange R))

/-- 係数変更した式を再評価した図式。値は変更後の定義域の点の一意な代表で計算する。 -/
def recomputed : Diagrams R S where
  toTensorStructure := structurePullback (i.mapScalars (algebraMap k R)) (extendStructure k R a.model)
  rel r := ((a.rel r).extended R).map
    (inputTensorBaseChange k (a.model.carrier ∘ i.onSort) R (S.relInputs r)).toLinearMap
  dom p := ((a.dom p).extended R).map
    (inputTensorBaseChange k (a.model.carrier ∘ i.onSort) R (S.partialArity p).inputs).toLinearMap
  partialValue p := ((a.value p).baseChange R).comp
    (tensor_locus_equiv R _ _ (a.dom p) (hd p) (hm p)).symm.toLinearMap

/-- 指定した交差・核と包含の条件で、二つの式の計算を図式全体で同定する。 -/
theorem square (hr : ∀ r, (a.rel r).Compatible R) :
    extendTensorAt R a.original hm = a.recomputed R hd hm := by
  let L := extendTensorAt R a.original hm
  let N := a.recomputed R hd hm
  have rel : L.rel = N.rel := funext fun r => tensor_locus R _ _ (a.rel r) (hr r)
  have dom : L.dom = N.dom := funext fun p => tensor_locus R _ _ (a.dom p) (hd p)
  refine domainData_ext (A := L) (B := N) (Functor.congr_obj (coefficient_square (R := R) i) a.model)
    (heq_of_eq rel) (heq_of_eq dom) ?_
  apply domainValues_heq (X := fun p : S.Partial => InputTensor R L.carrier (S.partialArity p).inputs)
    (Y := fun p : S.Partial => (L.carrier (S.partialArity p).output : Type u))
    (v := L.partialValue) (w := N.partialValue) dom
  intro p x y h
  let e := tensor_locus_equiv R _ _ (a.dom p) (hd p) (hm p)
  exact tensorPartialAt_apply (a.dom p).solutions (a.value p) (hm p) x (e.symm y)
    ((congrArg Subtype.val (e.apply_symm_apply y)).trans h.symm)

section Family
variable {D : Type v} (F : D → TensorClauses i)
  (rel : ∀ d r, ((F d).rel r).Compatible R) (dom : ∀ d p, ((F d).dom p).Compatible R)
  (mono : ∀ d p, Function.Injective (((F d).dom p).solutions.subtype.baseChange R))

/-- 全入力での再評価への自然同型。元の定義域と関係を保つ任意の射を許す。 -/
def comparison :
    let G := inducedFunctor (fun d => (F d).original)
    let L := extendTensorDiagramAt R G mono
    L ≅ L.copyObj (fun d => (F d).recomputed R (dom d) (mono d))
      (fun d => eqToIso ((F d).square R (dom d) (mono d) (rel d))) :=
  Functor.isoCopyObj _ _ _

end Family
end TensorClauses
end SHIGURE.Transport
