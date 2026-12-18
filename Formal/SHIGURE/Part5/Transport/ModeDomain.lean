import Formal.SHIGURE.Part3.SemanticChanges.CoefficientDomainTheorySemantics
import Formal.SHIGURE.Part5.Transport.ModeSquare
import Formal.SHIGURE.Part5.Transport.TensorDomainRead

/-!
# 構成14.4・定理14.5　指定定義域を持つテンソル図式の再添字づけ

## Implementation notes

第7章の `domainPullback` で関係と定義域の部分加群全体を引き戻す。
入力組での所属だけから部分加群を復元することはできないため、図式の射も
第4章の線形写像のまま扱う。第1章の構造と比較する段階で純テンソル上の
所属と値を調べる。全域操作と量には指定定義域を忘れた構造の比較を使う。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.DomainTest
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] {S T : Signature.{u}}

/-- 構成14.4 の原始名から、第7章の指定定義域付き代入を作る。
部分操作の入力列と出力 sort の対応は同じ arity の等式から得る。 -/
def ofNames (n : SignatureNames S T) : SpecifiedDomainSubstitution k S T where
  toSubstitution := .ofNames n
  relation := n.onRel
  partialOp := n.onPartial
  relationInputs := n.relInputs
  partialInputs p := congrArg Arity.inputs (n.partialArity p)
  partialOutput p := congrArg Arity.output (n.partialArity p)

/-- `ofNames` の入力同型は、各位置の値を保って入力組を移した後の純テンソルを与える。 -/
theorem inputs_tuple (n : SignatureNames S T) (A : Diagrams k T)
    {Γ : List S.SortType} {Δ : List T.SortType} (e : Γ.map n.onSort = Δ)
    (xs : Assignment (fun s => (A.carrier (n.onSort s) : Type u)) Γ) :
    domainInputs A.toTensorStructure n.onSort Γ Δ e
        (tensorTuple (domainStructure (ofNames n) A) xs) =
      tensorTuple A (e ▸ xs.mapSorts (X := fun t => (A.carrier t : Type u)) n.onSort) := by
  subst Δ
  refine (renamedArgumentsEquiv_tprod A.toTensorStructure n.onSort Γ
    (fun i => xs.get i.2)).trans ?_
  apply congrArg (PiTensorProduct.tprod k)
  funext i
  obtain ⟨⟨s,v⟩, rfl⟩ := (TensorPosition.mapEquiv n.onSort Γ).surjective i
  rw [TensorPosition.mapEquiv_apply]
  exact (renameArguments_mapSorts A.toTensorStructure n.onSort v (fun i => xs.get i.2)).trans
    (Assignment.mapSorts_apply (X := fun t => (A.carrier t : Type u)) n.onSort xs v).symm

/-- 部分操作の出力を戻す加群の同型は、台集合上で arity の等式による移送になる。 -/
private theorem output (A : Diagrams k T) {a b : Arity T.SortType} (e : a = b)
    (y : A.carrier b.output) :
    (eqToIso (congrArg A.carrier (congrArg Arity.output e).symm)).hom y =
      cast (congrArg (fun c => (A.carrier c.output : Type u)) e.symm) y := by
  cases e
  rfl

/-- 全域操作と量は指定定義域を追加しても変わらないので、元の構造の等式から取り出す。 -/
private theorem operations {L R : Structure S} (e : L = R) :
    HEq L.total R.total ∧ HEq L.quantity R.quantity := by
  cases e
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- 構成14.4 の対象での比較。全域部分の同定に、指定された関係・定義域の
逆像と、定義域上の線形写像の値の比較を加える。 -/
theorem read_restrict (n : SignatureNames S T) (A : Diagrams k T)
    (h : TensorTerm.nativeStructure (structurePullback (.ofNames n) A.toTensorStructure) =
      n.restrict (TensorTerm.nativeStructure A.toTensorStructure)) :
    tensorDomainStructure (domainStructure (ofNames n) A) =
      n.restrict (tensorDomainStructure A) := by
  let L := tensorDomainStructure (domainStructure (ofNames n) A)
  let R := n.restrict (tensorDomainStructure A)
  have domains : L.partialDomain = R.partialDomain := by
    funext p
    apply Set.ext
    intro xs
    exact iff_of_eq (congrArg (fun z => z ∈ A.dom (n.onPartial p))
      (inputs_tuple n A (congrArg Arity.inputs (n.partialArity p)) xs))
  refine Structure.ext (A := L) (B := R) rfl (operations h).1 ?_ (heq_of_eq domains)
    (Structure.partialValue_heq domains L.partialValue R.partialValue ?_) (operations h).2
  · apply heq_of_eq
    funext r
    apply Set.ext
    intro xs
    exact iff_of_eq (congrArg (fun z => z ∈ A.rel (n.onRel r))
      (inputs_tuple n A (n.relInputs r) xs))
  · intro p xs hx
    let e := congrArg Arity.inputs (n.partialArity p)
    let z : A.dom (n.onPartial p) := ⟨domainInputs A.toTensorStructure n.onSort _ _ e
      (tensorTuple (domainStructure (ofNames n) A) xs.val), xs.property⟩
    let w : A.dom (n.onPartial p) := ⟨tensorTuple A
      (e ▸ xs.val.mapSorts (X := fun t => (A.carrier t : Type u)) n.onSort), hx⟩
    have same : z = w := Subtype.ext (inputs_tuple n A e xs.val)
    refine (output A (n.partialArity p) (A.partialValue (n.onPartial p) z)).trans ?_
    exact congrArg (fun x => cast (congrArg (fun c => (A.carrier c.output : Type u))
      (n.partialArity p).symm) (A.partialValue (n.onPartial p) x)) same

/-- 構成14.4・定理14.5 の `Row.square` に用いる指定定義域付き図式の比較。
全域部分の読み出しの同定から、全図式とその間の全ての射での関手等式を導く。 -/
theorem square (n : SignatureNames S T)
    (h : ∀ A : TensorStructure k T, TensorTerm.nativeStructure (structurePullback (.ofNames n) A) =
      n.restrict (TensorTerm.nativeStructure A)) :
    domainPullback (ofNames n) ⋙ tensorDomainRead k S =
      tensorDomainRead k T ⋙ Exact.restrict n := by
  have obj (X : Diagrams k T) := read_restrict n X (h X.toTensorStructure)
  refine restrict_eq n _ _ obj ?_
  intro X Y f s x
  have hx : (eqToHom (obj X)).onSort s x = x := eq_of_heq (Row.eq_apply (obj X) s x)
  exact heq_of_eq (congrArg ((tensorDomainState f).onSort (n.onSort s)) hx.symm)

end SHIGURE.Transport.Exact.DomainTest
