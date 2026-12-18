import Formal.SHIGURE.Part5.Transport.TensorConstraint
import Formal.SHIGURE.Part5.Transport.CoefficientExamples

/-!
# 定理14.2　原始グラフと核の検査

## Implementation notes

整数上で一変数の部分操作のグラフを固定する。入力を 1 に指定することで
原始操作が異なる二図式を判別できる。同じ図式のスカラー型上で、同じ零部分加群を
表す二つの核が二元体への変更に対し異なる挙動を示す。
-/

noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorRealization TensorDomainStructure

/-- 一つの関係と一つの部分操作を持つ署名。 -/
def unary : Signature.{0} where
  SortType := Unit
  Total := Empty
  Quantity := Empty
  Rel := Unit
  Partial := Unit
  relInputs _ := [()]
  partialArity _ := ⟨[()], ()⟩
  totalArity := Empty.elim
  quantityArity := Empty.elim

/-- 整数上で全ての入力を許し、その整数倍を値とする。 -/
def integerModel (n : ℤ) : Diagrams ℤ unary where
  carrier _ := ModuleCat.of ℤ ℤ
  total f := Empty.elim f
  quantity q := Empty.elim q
  rel _ := ⊤
  dom _ := ⊤
  partialValue _ := n • (singleArgumentEquiv (fun _ : Unit => ModuleCat.of ℤ ℤ) ()).toLinearMap.comp
    (⊤ : Submodule ℤ (InputTensor ℤ (fun _ : Unit => ModuleCat.of ℤ ℤ) [()])).subtype

/-- 入力 1 で値 1 になるかを、同じグラフの式を使って調べる。 -/
theorem graph_one_iff (n : ℤ) :
    let p : Constraint (S := unary) (T := unary) ℤ id
      (.pair (.shape (.arguments [()])) (.shape (.sort ()))) := .graph ()
    (PiTensorProduct.tprod ℤ (fun _ : TensorPosition [()] => (1 : ℤ)), (1 : ℤ)) ∈
      p.eval (integerModel n) ↔ n = 1 := by
  intro p
  let one : InputTensor ℤ (fun _ : Unit => ModuleCat.of ℤ ℤ) [()] :=
    PiTensorProduct.tprod ℤ (fun _ => (1 : ℤ))
  let z : (integerModel n).dom () := ⟨one, Submodule.mem_top⟩
  have h : (integerModel n).partialValue () z = n := by
    change n * singleArgumentEquiv (fun _ : Unit => ModuleCat.of ℤ ℤ) () one = n
    unfold one
    rw [singleArgumentEquiv_tprod, mul_one]
  constructor
  · rintro ⟨x,hx⟩
    have h' : x = z := Subtype.ext (congrArg Prod.fst hx)
    subst x
    exact h.symm.trans (congrArg Prod.snd hx)
  · intro e
    exact ⟨z, Prod.ext rfl (h.trans e)⟩

/-- 二つの表示を同一図式で検査する。 -/
theorem kernel_example :
    let p : Constraint (S := unary) (T := unary) ℤ id (.shape .unit) :=
      .ker (.expr (.id .unit))
    let q : Constraint (S := unary) (T := unary) ℤ id (.shape .unit) :=
      .ker (.smul 2 (.expr (.id .unit)))
    p.eval (integerModel 1) = q.eval (integerModel 1) ∧
      p.Compatible (ZMod 2) (integerModel 1) ∧ ¬ q.Compatible (ZMod 2) (integerModel 1) := by
  intro p q
  refine ⟨?_, ?_, LinearDomain.twice_kernel_change.2.2⟩
  · change LinearMap.ker (LinearMap.id : ℤ →ₗ[ℤ] ℤ) = LinearMap.ker MinimalRing.IntegerExample.twice
    rw [LinearMap.ker_id, LinearDomain.twice_kernel_change.1]
  · change (LinearMap.ker (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).baseChange (ZMod 2) =
      LinearMap.ker ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).baseChange (ZMod 2))
    rw [LinearMap.baseChange_id, LinearMap.ker_id, LinearMap.ker_id, Submodule.baseChange_bot]

end SHIGURE.Transport.TensorClause
