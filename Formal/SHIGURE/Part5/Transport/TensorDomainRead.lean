import Formal.SHIGURE.Part5.Transport.TensorGraph
import Formal.SHIGURE.Part5.Transport.TensorObservation

/-!
# 定理14.2　指定した部分操作を含むテンソル図式の観測

## Implementation notes

第4章の図式射は部分加群全体で値を保つ。第1章の入力組で観測するときに
限り、その組の純テンソルを使う。部分加群を純テンソルの集合から復元する
必要はない。全域操作と量は第4章の nativeStructure を引き継ぎ、関係と
部分操作には図式の指定部分加群を使う。係数変更の可否はここでは問わない。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport
open TensorRealization TensorDomainStructure

variable {k : Type u} [CommRing k] {S T : Signature.{u}} {A B : Diagrams k S}

/-- 設定14.1の型付き入力を第4章の入力テンソルに送る。位置の反復も保持する。 -/
def tensorTuple (A : Diagrams k S) {Γ : List S.SortType}
    (xs : Assignment (fun s => A.carrier s) Γ) : InputTensor k A.carrier Γ :=
  PiTensorProduct.tprod k (fun i : TensorPosition Γ => xs.get i.2)

/-- 図式の入力写像は、純テンソル上では各位置の状態写像で計算できる。 -/
theorem tensorTuple_map (f : A ⟶ B) {Γ : List S.SortType}
    (xs : Assignment (fun s => A.carrier s) Γ) :
    inputMap (forgetHom f) Γ (tensorTuple A xs) =
      tensorTuple B (xs.map (fun s => (forgetHom f).onSort s)) :=
  PiTensorProduct.map_tprod (fun i : TensorPosition Γ => (forgetHom f).onSort i.1)
    (fun i => xs.get i.2)

/-- 第4章の関係と部分操作を第1章の構造へ読み出す。 -/
def tensorDomainStructure (A : Diagrams k S) : Structure S :=
  { TensorTerm.nativeStructure A.toTensorStructure with
    relation r := {xs | tensorTuple A xs ∈ A.rel r}
    partialDomain p := {xs | tensorTuple A xs ∈ A.dom p}
    partialValue p xs := A.partialValue p ⟨tensorTuple A xs.val, xs.property⟩ }

/-- 第4章の任意の図式射を入力・値の写像として読む。線形な因子分解を
readLinearArrow で取り出し、純テンソル上の値の可換性へ制限する。 -/
def tensorDomainState (f : A ⟶ B) :
    StructureMap (tensorDomainStructure A) (tensorDomainStructure B) where
  onSort s := (forgetHom f).onSort s
  total_comm := (tensorState (forgetHom f)).total_comm
  quantity_comm := (tensorState (forgetHom f)).quantity_comm
  relation_mem r xs hx := by
    change tensorTuple B (xs.map (fun s => (forgetHom f).onSort s)) ∈ B.rel r
    rw [← tensorTuple_map]
    exact (readLinearArrow f).relation r ⟨tensorTuple A xs, hx⟩
  partial_mem p xs hx := by
    change tensorTuple B (xs.map (fun s => (forgetHom f).onSort s)) ∈ B.dom p
    rw [← tensorTuple_map]
    exact (readLinearArrow f).domain p ⟨tensorTuple A xs, hx⟩
  partial_comm p xs := by
    refine ((readLinearArrow f).value p ⟨tensorTuple A xs.val, xs.property⟩).trans ?_
    exact congrArg (B.partialValue p) (Subtype.ext (tensorTuple_map f xs.val))

/-- 定理14.2の指定定義域を持つ図式から、評価 Atom を取れる構造への関手。 -/
def tensorDomainRead (k : Type u) [CommRing k] (S : Signature.{u}) :
    Diagrams k S ⥤ Structure S where
  obj := tensorDomainStructure
  map := tensorDomainState
  map_id _ := StructureMap.ext (fun _ _ => rfl)
  map_comp _ _ := StructureMap.ext (fun _ _ => rfl)

/-- 観測関手の関係は、指定された部分加群への所属を検査する。 -/
theorem tensorDomain_relation_iff (A : Diagrams k S) (r : S.Rel)
    (xs : Assignment (fun s => A.carrier s) (S.relInputs r)) :
    xs ∈ ((tensorDomainRead k S).obj A).relation r ↔ tensorTuple A xs ∈ A.rel r :=
  Iff.rfl

/-- 観測関手の定義可能性は、指定された定義域への所属を検査する。 -/
theorem tensorDomain_partial_iff (A : Diagrams k S) (p : S.Partial)
    (xs : Assignment (fun s => A.carrier s) (S.partialArity p).inputs) :
    xs ∈ ((tensorDomainRead k S).obj A).partialDomain p ↔ tensorTuple A xs ∈ A.dom p :=
  Iff.rfl

/-- 定理14.2の部分操作の観測。入力の所属とその入力での値を線形グラフへの
所属と同時に同定する。 -/
theorem tensorDomain_graph_iff (A : Diagrams k S) (p : S.Partial)
    (xs : Assignment (fun s => A.carrier s) (S.partialArity p).inputs)
    (y : A.carrier (S.partialArity p).output) :
    ((tensorDomainRead k S).obj A).Graph (.partialOp p) xs y ↔
      (tensorTuple A xs, y) ∈ TensorClause.valueGraph (A.dom p) (A.partialValue p) :=
  (TensorClause.mem_graph (A.dom p) (A.partialValue p) (tensorTuple A xs) y).symm

/-- 引き戻した図式の部分操作を読むことは、翻訳先の実際の関係と部分操作で
グラフの式を評価することと同値。機能性は引き戻しの構成に使う。 -/
theorem TensorClause.Translation.read_graph_iff
    {i : SemanticChanges.TensorTheory.Substitution k S T}
    (d : TensorClause.Translation i) (M : Diagrams k T)
    (h : ∀ p, Function.Injective (TensorClause.project ((d.graph p).eval M)))
    (p : S.Partial)
    (xs : Assignment (fun s => M.carrier (i.onSort s)) (S.partialArity p).inputs)
    (y : M.carrier (i.onSort (S.partialArity p).output)) :
    ((tensorDomainRead k S).obj (d.reduct M h)).Graph (.partialOp p) xs y ↔
      (tensorTuple (d.reduct M h) xs, y) ∈ (d.graph p).eval M := by
  rw [tensorDomain_graph_iff, d.reduct_graph M h p]

end SHIGURE.Transport
