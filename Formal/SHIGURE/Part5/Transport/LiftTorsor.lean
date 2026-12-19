import Formal.SHIGURE.Part5.Transport.Lift
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.GroupTheory.Coset.Basic

/-!
# 定理15.8　適合する持ち上げ全体への核の右作用

## Implementation notes

定理15.8 の群準同型と部分群 Γ を固定する。右作用は mathlib の反対群の
`MulAction` として与え、`γ <• k` が Γ 内の積 `γ * k` になるようにする。
核をそのまま左から作用させると、非可換群で本文の差 γ₀⁻¹γ と順序が合わない。
空のファイバーも許し、`MonoidHom.fiberEquivKer` の基点には本文で固定した
持ち上げを使う。Δ への全射性は不要で、保存条件は最後の Δ 値の等式にだけ使う。
-/

namespace SHIGURE.Transport.Lifting

open MulOpposite
open scoped Pointwise RightActions

variable {G Q : Type*} [Group G] [Group Q] {r : G →* Q} {Γ : Subgroup G} {δ : Q}

namespace Fiber

/-- 定理15.8 の核の右作用。持ち上げの像が δ であることと核の所属条件から
作用の閉性を得る。単位律と合成律は Γ の群法則による。 -/
instance rightMulAction : MulAction (kernel r Γ)ᵐᵒᵖ (Fiber r Γ δ) where
  smul k γ := ⟨γ.val * k.unop.val, by
    rw [Subgroup.coe_mul, map_mul, γ.property, (mem_kernel r Γ _).mp k.unop.property, mul_one]⟩
  one_smul γ := Subtype.ext (mul_one γ.val)
  mul_smul a b γ := Subtype.ext (mul_assoc γ.val b.unop.val a.unop.val).symm

/-- 定理15.8 の右作用を、指定した持ち上げと核の元の積に戻す API。 -/
theorem val_smul (γ : Fiber r Γ δ) (k : kernel r Γ) :
    (γ <• k).val = γ.val * k.val := rfl

/-- 定理15.8 の基点 γ₀ から全持ち上げへの全単射。γ₀ の像が δ であることを
使って制限準同型のファイバーを同定する。 -/
def kernelEquiv (γ₀ : Fiber r Γ δ) : kernel r Γ ≃ Fiber r Γ δ :=
  ((r.comp Γ.subtype).fiberEquivKer γ₀.val).symm.trans
    (Equiv.setCongr (t := {g : Γ | r g = δ}) (by
      ext g
      change r g = r γ₀.val ↔ r g = δ
      rw [γ₀.property]))

/-- 定理15.8 の全単射の順方向は基点への核の右作用。 -/
theorem kernelEquiv_apply (γ₀ : Fiber r Γ δ) (k : kernel r Γ) :
    kernelEquiv γ₀ k = γ₀ <• k := rfl

/-- 定理15.8 の全単射の逆方向。二つの持ち上げが同じ像をもつので差は核に属する。 -/
theorem kernelEquiv_symm_apply (γ₀ γ : Fiber r Γ δ) :
    ((kernelEquiv γ₀).symm γ).val = γ₀.val⁻¹ * γ.val := rfl

/-- 定理15.8 の主張。基点と任意の持ち上げの間の差が一意に存在する。 -/
theorem existsUnique_smul_eq (γ₀ γ : Fiber r Γ δ) :
    ∃! k : kernel r Γ, γ₀ <• k = γ :=
  (Function.bijective_iff_existsUnique _).mp (kernelEquiv γ₀).bijective γ

/-- 定理15.8 の自由性。各持ち上げからの全単射の単射性を使う。 -/
instance isCancelSMul : IsCancelSMul (kernel r Γ)ᵐᵒᵖ (Fiber r Γ δ) where
  right_cancel' a b γ h := unop_injective ((kernelEquiv γ).injective
    (show kernelEquiv γ a.unop = kernelEquiv γ b.unop from h))

/-- 定理15.8 の推移性。二つの持ち上げの差を反対群の元に移す。 -/
instance isPretransitive : MulAction.IsPretransitive (kernel r Γ)ᵐᵒᵖ (Fiber r Γ δ) where
  exists_smul_eq γ₀ γ := ⟨op ((kernelEquiv γ₀).symm γ), (kernelEquiv γ₀).apply_symm_apply γ⟩

/-- 定理15.8 の集合等式。基点があれば、同じ像をもつ元の全体が左剰余類 γ₀L になる。 -/
theorem eq_leftCoset (γ₀ : Fiber r Γ δ) :
    {g : Γ | r g = δ} = γ₀.val • (kernel r Γ : Set Γ) := by
  ext g
  rw [Set.mem_setOf_eq, mem_leftCoset_iff, SetLike.mem_coe, mem_kernel,
    Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, γ₀.property, inv_mul_eq_one, eq_comm]

end Fiber

/-- 定理15.8 の保存条件と δ ∈ Δ のもと、指定した持ち上げを基点に
Δ 値の制限準同型の逆像をその核の左剰余類として記述する。 -/
theorem restricted_preimage_eq_leftCoset {Δ : Subgroup Q} (h : Γ.map r ≤ Δ)
    (δ : Δ) (γ₀ : Fiber r Γ δ) :
    (restricted r Γ Δ h) ⁻¹' {δ} = γ₀.val • ((restricted r Γ Δ h).ker : Set Γ) := by
  rw [restricted_ker, ← γ₀.eq_leftCoset]
  ext g
  rw [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, restricted_apply]
  rfl

end SHIGURE.Transport.Lifting
