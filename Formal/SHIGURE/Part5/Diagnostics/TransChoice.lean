import Formal.SHIGURE.Part5.Diagnostics.TransFormula

/-!
# 定理16.6　代表と水平成分の選択独立性

## Implementation notes

同じ垂直代表に対する持ち上げの差を順像係数の一次に降ろし、その微分を二次の評価の単射性で判定する。代表の交換は B₀H が零であることを用いる。
-/

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

variable {r : R m hm} {z z' : Dual ℚ (Ev m)} {w w' : Dual ℚ (Eh m)}

/-- 定理16.6 で同じ垂直代表を持ち上げたとき、二つの水平成分の差は P の一次から来る。 -/
theorem lift_difference (hw : Balances m z w) (hw' : Balances m z w') :
    ∃ y : Links m hm → ℚ, (eps m hm).f 1 y = edgeLift m z w - edgeLift m z w' := by
  apply (one_preimage m hm _).mp
  rw [map_sub]
  apply sub_eq_zero.mpr
  apply LinearMap.ext
  intro v
  obtain ⟨x,hx⟩ := v.2.property
  rw [edgeLift_restrict, edgeLift_restrict, ← hx, hw x, hw' x]

/-- 定理16.6 の λ の選択の差を H に作用させると順像係数の微分の像に入る。 -/
theorem face_difference (hz : Represents m hm r z) (hw : Balances m z w)
    (hw' : Balances m z w') :
    ∃ y : Links m hm → ℚ, (middle m hm).d1 ℚ y = faceValue m w - faceValue m w' := by
  obtain ⟨y,hy⟩ := lift_difference m hm hw hw'
  refine ⟨y,eps_two_injective m hm ?_⟩
  have e := ModuleCat.hom_ext_iff.mp ((eps m hm).comm 1 2)
  have g := LinearMap.congr_fun e y
  change K.d1 ℚ ((eps m hm).f 1 y) = (eps m hm).f 2 ((middle m hm).d1 ℚ y) at g
  rw [← g, hy, map_sub, ← eps_faceValue m hm hz hw, ← eps_faceValue m hm hz hw']
  exact (map_sub ((eps m hm).f 2).hom (faceValue m w) (faceValue m w')).symm

include hm in
/-- 定理16.6 の z を γA だけ動かすとき、水平成分を γB₀ だけ動かせば λH は同一。 -/
theorem face_shift (hw : Balances m z w) (γ : Dual ℚ (Chains K.V)) :
    Balances m (z + γ.comp (A m)) (w + γ.comp (B₀ m)) ∧
      faceValue m (w + γ.comp (B₀ m)) = faceValue m w := by
  refine ⟨balance_add m hw γ,?_⟩
  funext t
  exact LinearMap.congr_fun (balance_add_comp_H m hm w γ)
    (single ⟨t.2.val,Option.isSome_iff_exists.mpr ⟨t.1,t.2.property⟩⟩ 1)

/-- 定理16.6 の任意の二つの垂直代表と水平成分が同じコホモロジー類を定める。 -/
theorem τ_independent (hz : Represents m hm r z) (hw : Balances m z w)
    (hz' : Represents m hm r z') (hw' : Balances m z' w') :
    classOf (direct m hm) 2 ⟨faceValue m w,closed_two m hm _⟩ =
      classOf (direct m hm) 2 ⟨faceValue m w',closed_two m hm _⟩ :=
  (τ_formula m hm hz hw).symm.trans (τ_formula m hm hz' hw')

end SHIGURE.Diagnostic.Image
