import Formal.SHIGURE.Part5.Diagnostics.DivideRetract
import Formal.SHIGURE.Part5.Diagnostics.DivideSection

/-!
# 定理16.22　辺分割と再三角形化の強変形収縮

§16.8 のセル系 `K`、分割する辺 `e`、任意の可換係数環 `Λ` から式(16.22a)を構成する。

## Implementation notes

端点だけでは出現別の辺を区別できないため、出現の名前から `h₁` の像を取り、
`Finsupp.linearCombination` で全鎖に延長する。中心面は各位置の辺の像を
`s` に用いた `extra` で表して計算する。同じ面の重複出現や空の出現集合にも
共通の符号計算を使える。
-/

open Finsupp (single linearCombination linearCombination_single)
open scoped Classical
universe u w

noncomputable section
namespace SHIGURE.Diagnostic.Deformation.Division
variable {K : Cells.{u}} (e : K.E) (Λ : Type w) [CommRing Λ]

local notation "L" => cells (K := K) e

/-- 定理16.22 の辺分割の頂点成分。新頂点を始点からの辺 `c` に送る。 -/
def h₀ : ((L).V →₀ Λ) →ₗ[Λ] ((L).E →₀ Λ) :=
  linearCombination Λ fun | none => single none 1 | some _ => 0

/-- 定理16.22 の辺分割の辺成分。出現辺を追加面に負号を付けて送る。 -/
def h₁ : ((L).E →₀ Λ) →ₗ[Λ] ((L).F →₀ Λ) :=
  linearCombination Λ fun | some (some (.inr o)) => -single (.inr o) 1 | _ => 0

/-- 定理16.22 の `h₀` の基底公式。指定辺の両端点を含む旧頂点で零となる。 -/
theorem h₀_single (x : Option K.V) :
    h₀ (K := K) e Λ (single x 1) = match x with
      | none => single none 1
      | some _ => 0 := by
  cases x <;> simp only [h₀, linearCombination_single, one_smul]

/-- 定理16.22 の `h₁` の基底公式。辺 `c,b` と保持辺では零となる。 -/
theorem h₁_single (x : Option (Option (Link (K := K) e))) :
    h₁ (K := K) e Λ (single x 1) = match x with
      | some (some (.inr o)) => -single (.inr o) 1
      | _ => 0 := by
  rcases x with _ | (_ | (a | o)) <;> simp only [h₁, linearCombination_single, one_smul]

local notation "R" => r (K := K) e Λ
local notation "S" => s (K := K) e Λ
local notation "H₀" => h₀ (K := K) e Λ
local notation "H₁" => h₁ (K := K) e Λ

/-- 式(16.22a)の左逆の面成分に用いる計算。§16.8 の各位置の追加項は収縮で消える。 -/
private theorem r_extra (g : K.F) (i : Fin 3) : (R).f (extra e Λ g i) = 0 := by
  by_cases h : side K g i = e
  · rw [extra_of_eq e Λ g i h, r_f]
  · rw [extra_of_ne e Λ g i h, map_zero]

/-- 式(16.22a)の中心面に用いる計算。§16.8 の各位置の辺から同じ位置の追加項を得る。 -/
private theorem h₁_link (g : K.F) (i : Fin 3) :
    H₁ (single (some (some (link e g i))) 1) = -extra e Λ g i := by
  by_cases h : side K g i = e
  · rw [link_of_eq e g i h, h₁_single, extra_of_eq e Λ g i h]
  · rw [link_of_ne e g i h, h₁_single, extra_of_ne e Λ g i h, neg_zero]

/-- 式(16.22a)の辺の計算。§16.8 の分割で `b` は頂点成分、出現辺は辺成分から復元する。 -/
private theorem hom_edge (x : (L).E) :
    single x 1 - (S).e ((R).e (single x 1)) =
      (L).boundary2 Λ (H₁ (single x 1)) + H₀ ((L).boundary1 Λ (single x 1)) := by
  change Option (Option (Link (K := K) e)) at x
  rw [r_e, h₁_single, Cells.boundary1_single, map_sub, h₀_single, h₀_single]
  rcases x with _ | (_ | (a | o))
  · simp only [map_zero, sub_zero, zero_add]
    exact (sub_zero (single (α := (L).E) none (1 : Λ))).symm
  · change single _ _ - (S).e (single e 1) =
      (L).boundary2 Λ 0 + (0 - single (α := (L).E) none 1)
    rw [s_e, dif_pos rfl, map_zero, zero_add, sub_add_eq_sub_sub_swap, sub_self]
  · change single _ _ - (S).e (single a.val 1) = (L).boundary2 Λ 0 + (0 - 0)
    rw [s_e, dif_neg a.property, map_zero, sub_self, sub_self, add_zero]
  · change single _ _ - (S).e (single e 1) =
      (L).boundary2 Λ (-single (.inr o) 1) + (0 - 0)
    rw [s_e, dif_pos rfl, map_neg, Cells.boundary2_single, sub_self, add_zero,
      sub_add_eq_add_sub, neg_sub]
    rfl

/-- 式(16.22a)の面の計算。§16.8 の中心面の三辺には位置ごとの符号を適用する。 -/
private theorem hom_face (x : (L).F) :
    single x 1 - (S).f ((R).f (single x 1)) = H₁ ((L).boundary2 Λ (single x 1)) := by
  change K.F ⊕ Occ (K := K) e at x
  rw [r_f, Cells.boundary2_single, map_add, map_sub]
  rcases x with g | o
  · change single _ _ - (S).f (single g 1) =
      H₁ (single (some (some (link e g 0))) 1) - H₁ (single (some (some (link e g 1))) 1) +
        H₁ (single (some (some (link e g 2))) 1)
    rw [s_f, h₁_link, h₁_link, h₁_link, sub_add_eq_sub_sub, sub_self, zero_sub, neg_add, neg_sub']
  · change single _ _ - (S).f 0 = H₁ (single none 1) -
      H₁ (single (some (some (.inr o))) 1) + H₁ (single (some none) 1)
    simp only [map_zero, sub_zero, h₁_single, zero_sub, neg_neg, add_zero]

/-- 定理16.22 の辺分割と再三角形化に対する強変形収縮。§16.8 の任意の辺と
可換係数環で式(16.22a)を与え、端点の相異性や出現数を仮定しない。 -/
def strong : Strong K (cells (K := K) e) Λ where
  r := R
  s := S
  h₀ := H₀
  h₁ := H₁
  rs₀ := on_basis ((R).v.comp (S).v) LinearMap.id fun x => by
    rw [LinearMap.comp_apply, s_v]
    exact r_v (K := K) e Λ (some x)
  rs₁ := on_basis ((R).e.comp (S).e) LinearMap.id fun x => by
    rw [LinearMap.comp_apply, s_e]
    by_cases h : x = e
    · subst x
      rw [dif_pos rfl, map_add, r_e, r_e]
      exact zero_add (single e 1)
    · rw [dif_neg h, r_e]
      rfl
  rs₂ := on_basis ((R).f.comp (S).f) LinearMap.id fun x => by
    rw [LinearMap.comp_apply, s_f, map_add, r_f, map_add, map_sub, r_extra, r_extra,
      r_extra, sub_self, add_zero, add_zero]
    rfl
  hom₀ := on_basis (LinearMap.id - (S).v.comp (R).v) (((L).boundary1 Λ).comp H₀) fun x => by
    change Option K.V at x
    cases x <;> simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      r_v, s_v, h₀_single, Cells.boundary1_single, sub_self, map_zero]
    rfl
  hom₁ := on_basis (LinearMap.id - (S).e.comp (R).e)
    (((L).boundary2 Λ).comp H₁ + (H₀).comp ((L).boundary1 Λ)) (hom_edge (K := K) e Λ)
  hom₂ := on_basis (LinearMap.id - (S).f.comp (R).f)
    ((H₁).comp ((L).boundary2 Λ)) (hom_face (K := K) e Λ)

end SHIGURE.Diagnostic.Deformation.Division
