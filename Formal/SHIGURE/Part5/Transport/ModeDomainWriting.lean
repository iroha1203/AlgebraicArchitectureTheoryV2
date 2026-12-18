import Formal.SHIGURE.Part5.Transport.ModeTensorWriting
import Formal.SHIGURE.Part5.Transport.ModeDomain

/-!
# 定理14.5　指定定義域を伴う図式でのテンソル式の導出

## Implementation notes

第7章のテンソル式は全域操作と量から作る。関係と部分操作が存在する
元の図式から、この二種類だけを取り出す。これにより第7章の導出木の
健全性を使い、図式の定義域と関係を使う Law は元の正の式のまま課す。
-/

open CategoryTheory
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.DomainTest
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] {S T : Signature.{u}}

/-- 全域のテンソル式に現れる原始名。 -/
def core (S : Signature.{u}) : Signature.{u} where
  SortType := S.SortType
  Total := S.Total
  Quantity := S.Quantity
  Partial := PEmpty
  Rel := PEmpty
  totalArity := S.totalArity
  quantityArity := S.quantityArity
  partialArity := PEmpty.elim
  relInputs := PEmpty.elim

/-- 署名の対応から全域式で使う対応を得る。 -/
def coreNames (n : SignatureNames S T) : SignatureNames (core S) (core T) where
  onSort := n.onSort
  onTotal := n.onTotal
  onQuantity := n.onQuantity
  onRel := PEmpty.elim
  onPartial := PEmpty.elim
  totalArity := n.totalArity
  quantityArity := n.quantityArity
  partialArity := fun p => nomatch p
  relInputs := fun r => nomatch r

/-- 担体と多重線形写像をそのまま取り出す。 -/
def underlying (A : TensorStructure k S) : TensorStructure k (core S) :=
  ⟨A.carrier,A.total,A.quantity⟩

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K) (L : ∀ a, TensorTest.Equations k (core (r.obj a).lang.P.signature))

/-- 元の図式の全域式の宣言と許可射。 -/
abbrev PresentationData :=
  TensorTest.Writing L (fun f => coreNames (r.map f).lang.names)

variable (W : PresentationData r L) {a b : J}

/-- 指定部分加群のある理論でも、完全対応は全域式の添付木の支持を反映する。 -/
theorem exact_support (e : a ≅ b) (i : W.index.obj a) (t : TensorTest.Entry _ (W.index.obj a)) :
    t.move (coreNames (r.map e.hom).lang.names) (W.index.map e.hom) ∈
      W.support b (W.index.map e.hom i) ↔ t ∈ W.support a i := by
  apply W.support_iff e
  have h := congrArg (fun f => f.lang.names) (r.mapIso e).hom_inv_id
  simp only [coreNames,SignatureNames.comp,SignatureNames.identity, SignatureNames.mk.injEq]
  refine ⟨congrArg SignatureNames.onSort h,congrArg SignatureNames.onTotal h,?_,?_,
    congrArg SignatureNames.onQuantity h⟩ <;> funext i <;> cases i

/-- 元の必須式が相手の導出式でも許可する、全域部分での解釈。 -/
def interpretationOf (f : a ⟶ b) :
    SemanticChanges.TensorTheory.Interpretation (L a).presentation (L b).presentation where
  toSubstitution := .ofNames (coreNames (r.map f).lang.names)
  lawProof i := Classical.choice (W.derives f i)

include W in
/-- 引き戻しの全域成分で、第7章の導出の健全性を適用する。 -/
theorem tensor_laws (f : a ⟶ b) (A : Diagrams k (r.obj b).lang.P.signature)
    (h : modelsProperty (L b).presentation k (underlying A.toTensorStructure)) :
    modelsProperty (L a).presentation k
      (underlying (domainStructure (ofNames (r.map f).lang.names) A).toTensorStructure) := by
  let B : Models (L b).presentation k := ⟨underlying A.toTensorStructure,h⟩
  have H := ((modelPullback (interpretationOf r L W f) k).obj B).property
  let n := (r.map f).lang.names
  change modelsProperty (L a).presentation k (structurePullback
    ((Substitution.ofNames (coreNames n)).mapScalars (algebraMap k k)) (underlying A.toTensorStructure)) at H
  rw [mapScalars_names,structurePullback_ofNames] at H
  change modelsProperty (L a).presentation k (underlying (structurePullback (.ofNames n) A.toTensorStructure))
  rw [structurePullback_ofNames]
  exact H

end SHIGURE.Transport.Exact.DomainTest
