import Formal.SHIGURE.Part5.Transport.ModeDomainInputs
import Formal.SHIGURE.Part5.Transport.ModeTensorTheory

/-!
# 構成14.4　指定定義域を持つ実現での恒等と合成

## Implementation notes

全域部分は第7章の代入の合成を用いる。部分操作は定義域の逆像に加え、
その上の写像を比較する。ここでは部分加群の生成系に条件を置かない。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.DomainTest
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] {S T V : Signature.{u}}

/-- 恒等の名前替えは指定部分加群とその上の値を変えない。 -/
theorem identity (A : Diagrams k S) : domainStructure (ofNames (.identity S)) A = A := by
  let L := domainStructure (ofNames (.identity S)) A
  have hr : L.rel = A.rel := by
    funext r
    change (A.rel r).comap (input (.identity S) A (List.map_id _)) = _
    exact (congrArg (A.rel r).comap (inputs_id A _)).trans rfl
  have hd : L.dom = A.dom := by
    funext p
    change (A.dom p).comap (input (.identity S) A (List.map_id _)) = _
    exact (congrArg (A.dom p).comap (inputs_id A _)).trans rfl
  refine domainData_ext (A := L) (B := A) (Functor.congr_obj pullback_id A.toTensorStructure)
    (heq_of_eq hr) (heq_of_eq hd) ?_
  apply domainValues_heq (X := fun p : S.Partial => InputTensor k L.carrier (S.partialArity p).inputs)
    (Y := fun p : S.Partial => (L.carrier (S.partialArity p).output : Type u))
    (v := L.partialValue) (w := A.partialValue) hd
  intro p x y h
  refine congrArg (A.partialValue p) (Subtype.ext ?_)
  exact (LinearMap.congr_fun (inputs_id A _) x.val).trans h

/-- 二段の出力 sort の同定。 -/
private theorem output_comp (A : Diagrams k V) (m : T.SortType → V.SortType)
    {s t : T.SortType} {v : V.SortType} (e : s = t) (d : m t = v) (h : m s = v)
    (x : A.carrier v) :
    (eqToIso (congrArg (A.carrier ∘ m) e.symm)).hom
      ((eqToIso (congrArg A.carrier d.symm)).hom x) =
    (eqToIso (congrArg A.carrier h.symm)).hom x := by
  cases e
  cases d
  rfl

/-- 二段の名前替えを合成した名前による引き戻しと比較する。 -/
theorem composition (n : SignatureNames S T) (m : SignatureNames T V) (A : Diagrams k V) :
    domainStructure (ofNames n) (domainStructure (ofNames m) A) =
      domainStructure (ofNames (m.comp n)) A := by
  let L := domainStructure (ofNames n) (domainStructure (ofNames m) A)
  let N := domainStructure (ofNames (m.comp n)) A
  have hr : L.rel = N.rel := by
    funext r
    exact congrArg (A.rel (m.onRel (n.onRel r))).comap
      (inputs_comp n m A (n.relInputs r) (m.relInputs _) ((m.comp n).relInputs r))
  have hd : L.dom = N.dom := by
    funext p
    exact congrArg (A.dom (m.onPartial (n.onPartial p))).comap
      (inputs_comp n m A ((ofNames (k := k) n).partialInputs p)
        ((ofNames (k := k) m).partialInputs (n.onPartial p))
        ((ofNames (k := k) (m.comp n)).partialInputs p))
  have he := pullback_comp (Substitution.ofNames (k := k) n) (.ofNames m)
  rw [TensorTest.names_comp] at he
  refine domainData_ext (A := L) (B := N) (Functor.congr_obj he A.toTensorStructure)
    (heq_of_eq hr) (heq_of_eq hd) ?_
  apply domainValues_heq (X := fun p : S.Partial => InputTensor k L.carrier (S.partialArity p).inputs)
    (Y := fun p : S.Partial => (L.carrier (S.partialArity p).output : Type u))
    (v := L.partialValue) (w := N.partialValue) hd
  intro p x y h
  let q := n.onPartial p
  let z : A.dom (m.onPartial q) :=
    ⟨input m A ((ofNames (k := k) m).partialInputs q)
      (input n (domainStructure (ofNames m) A) ((ofNames (k := k) n).partialInputs p) x.val),x.property⟩
  let w : A.dom (m.onPartial q) :=
    ⟨input (m.comp n) A ((ofNames (k := k) (m.comp n)).partialInputs p) y.val,y.property⟩
  have hw : z = w := by
    apply Subtype.ext
    exact (LinearMap.congr_fun (inputs_comp n m A ((ofNames (k := k) n).partialInputs p)
      ((ofNames (k := k) m).partialInputs q) ((ofNames (k := k) (m.comp n)).partialInputs p))
        x.val).trans (congrArg (input (m.comp n) A ((ofNames (k := k) (m.comp n)).partialInputs p)) h)
  refine (output_comp A m.onSort ((ofNames (k := k) n).partialOutput p)
    ((ofNames (k := k) m).partialOutput q) ((ofNames (k := k) (m.comp n)).partialOutput p)
    (A.partialValue _ z)).trans ?_
  rw [hw]
  rfl

end SHIGURE.Transport.Exact.DomainTest
