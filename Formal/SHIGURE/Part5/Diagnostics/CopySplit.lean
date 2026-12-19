import Formal.SHIGURE.Part5.Diagnostics.CopyBase

/-!
# 例16.23　複製した面の差による鎖の直和分解

## Implementation notes

§16.8 の有限セル系と可換係数環を使う。旧面を残す条件が `h`、別名の新面を
一枚だけ加える条件が `hx` と `all` である。これらを面の名前について述べると、
全体と支持で選んだ部分セル系の両方で同じ式を使える。
単に新旧の名前で座標を分けると、新面の微分が旧面の微分と重なる。
そこで二項直和を加群の積で表し、第一成分に収縮を取って第二成分の基底を面の差にする。
低次数の恒等写像は `collapse_low` による。
-/

open Finsupp
universe u r
noncomputable section
namespace SHIGURE.Diagnostic.Duplicate
open Deformation

variable (K : Cells.{u}) {X : Type u} [Finite X] (π : X → K.F) (ι : K.F → X)
  (x : X) (h : Function.LeftInverse π ι) (hx : x ∉ Set.range ι)
  (all : ∀ y : X, y = x ∨ y ∈ Set.range ι) (Λ : Type r) [CommRing Λ]

/-- 例16.23 の二次鎖の分解。旧面の保存と新面の一意性から両側の逆を構成する。 -/
def split : (X →₀ Λ) ≃ₗ[Λ] (K.F →₀ Λ) × Λ where
  toLinearMap := (collapse K π Λ).f.prod (lapply x)
  invFun p := mapDomain ι p.1 + (single x p.2 - single (ι (π x)) p.2)
  left_inv := by
    intro z
    change mapDomain ι (mapDomain π z) + (single x (z x) - single (ι (π x)) (z x)) = z
    induction z using Finsupp.induction_linear with
    | zero => simp only [mapDomain_zero, zero_apply, single_zero, sub_zero, add_zero]
    | add a b ha hb =>
      rw [mapDomain_add, mapDomain_add, add_apply, single_add, single_add,
        add_sub_add_comm, add_add_add_comm, ha, hb]
    | single y c =>
      rw [mapDomain_single, mapDomain_single]
      rcases all y with rfl | ⟨g, rfl⟩
      · rw [single_eq_same, add_comm, sub_add_cancel]
      · rw [single_eq_of_ne (show x ≠ ι g from fun e => hx ⟨g, e.symm⟩), h g,
          single_zero, single_zero, sub_zero, add_zero]
  right_inv := by
    rintro ⟨z, c⟩
    apply Prod.ext
    · change (collapse K π Λ).f (mapDomain ι z + (single x c - single (ι (π x)) c)) = z
      rw [map_add, map_sub, collapse_single, collapse_single, h (π x), sub_self, add_zero]
      change mapDomain π (mapDomain ι z) = z
      rw [← mapDomain_comp, show π ∘ ι = id from funext h, mapDomain_id]
    · change (mapDomain ι z + (single x c - single (ι (π x)) c)) x = c
      rw [add_apply, mapDomain_notin_range z x hx, sub_apply, single_eq_same,
        single_eq_of_ne (show x ≠ ι (π x) from fun e => hx ⟨π x, e.symm⟩), sub_zero, zero_add]

/-- 例16.23 の `r = (1,0)`。新面一枚の分解の第一射影は収縮そのものである。 -/
theorem split_fst (z : X →₀ Λ) :
    (split K π ι x h hx all Λ z).1 = (collapse K π Λ).f z := rfl

/-- 例16.23 の分解で、別名の新面の係数が第二射影を与える。 -/
theorem split_snd (z : X →₀ Λ) :
    (split K π ι x h hx all Λ z).2 = z x := rfl

/-- 例16.23 の逆写像。旧面の包含に、新面と複製元の差の倍を加える。 -/
theorem split_symm_apply (z : K.F →₀ Λ) (c : Λ) :
    (split K π ι x h hx all Λ).symm (z, c) =
      mapDomain ι z + (single x c - single (ι (π x)) c) := rfl

/-- 例16.23 の新しい直和因子の基底。複製元を引く順序が余核の符号を決める。 -/
theorem split_symm_zero_one :
    (split K π ι x h hx all Λ).symm (0, 1) = single x 1 - single (ι (π x)) 1 := by
  rw [split_symm_apply, mapDomain_zero, zero_add]

/-- 例16.23 の鎖の直和分解。複製した面があるとき、二次の微分は第一射影を経由する。 -/
theorem boundary2_split (z : X →₀ Λ) :
    (faces K π).boundary2 Λ z = K.boundary2 Λ (split K π ι x h hx all Λ z).1 :=
  ((collapse K π Λ).comm₂ z).symm

/-- 例16.23 の逆写像も微分と可換であり、面の差の係数は微分に寄与しない。 -/
theorem boundary2_split_symm (z : K.F →₀ Λ) (c : Λ) :
    (faces K π).boundary2 Λ ((split K π ι x h hx all Λ).symm (z, c)) = K.boundary2 Λ z := by
  rw [boundary2_split K π ι x h hx all, LinearEquiv.apply_symm_apply]

end SHIGURE.Diagnostic.Duplicate
