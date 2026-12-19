import Formal.SHIGURE.Part5.Operations.Actual
import Formal.SHIGURE.Part5.Operations.GraphWeight

/-!
# 構成16.12　局所状態の遷移と指定障害

## Implementation notes

局所 torsor を原点表示し、有向辺の遷移を平行移動にする。指定障害の生成には診断側の読み取りを使わない。
-/

open CategoryTheory
universe u z
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} (K : Cells.{z}) (R : L × S → L × S → Prop)

variable (ξ : K.E → Moves R)

/-- 構成16.12 の局所状態の輸送。向きを指定すれば逆向きも同じ式で扱える。 -/
def transition (x y : K.V) : Equiv.Perm (Moves R) := Equiv.addRight (weight K ξ x y)

/-- 構成16.12 のセルの向きに沿う遷移は指定した平行移動。 -/
theorem transition_forward (h : Simple K) (e : K.E) (x : Moves R) :
    transition K R ξ (K.s e) (K.t e) x = x + ξ e := by
  change x + weight K ξ _ _ = _
  rw [weight_forward K h]

/-- 構成16.12 の逆向きへの遷移は逆写像。 -/
theorem transition_reverse (h : Simple K) (x y : K.V) :
    transition K R ξ y x = (transition K R ξ x y).symm := by
  ext z
  apply (transition K R ξ x y).injective
  rw [Equiv.apply_symm_apply]
  change z + weight K ξ y x + weight K ξ x y = z
  rw [weight_swap K h,add_assoc,neg_add_cancel,add_zero]

variable (p : K.V → Moves R)

/-- 構成16.12 の実際の不一致。 -/
def mismatch (e : K.E) : Moves R := ξ e + p (K.s e) - p (K.t e)

/-- 構成16.12 の原点表示での不一致の座標。辺値の計算には単純性を要しない。 -/
theorem mismatch_coord (e : K.E) :
    mismatch K R ξ p e = ξ e + p (K.s e) - p (K.t e) := rfl

/-- 構成16.12 の不一致は輸送した状態から到着側の状態を引いた値。 -/
theorem mismatch_apply (h : Simple K) (e : K.E) :
    mismatch K R ξ p e = transition K R ξ (K.s e) (K.t e) (p (K.s e)) - p (K.t e) := by
  rw [transition_forward K R ξ h,add_comm,mismatch]

/-- 構成16.12 の指定された実際の障害。 -/
def obstruction := edgeClass K R (mismatch K R ξ p)

/-- 構成16.12 の実際の障害は指定した不一致の類である。 -/
theorem obstruction_eq_edgeClass :
    obstruction K R ξ p = edgeClass K R (mismatch K R ξ p) := rfl

/-- 構成16.12 の補正後の不一致の変化。 -/
theorem mismatch_add (n : K.V → Moves R) :
    mismatch K R ξ (p+n) = mismatch K R ξ p - diff K R n := by
  funext e
  simp only [mismatch,Pi.add_apply,Pi.sub_apply,diff_apply]
  abel

end SHIGURE.Diagnostic.Operation
