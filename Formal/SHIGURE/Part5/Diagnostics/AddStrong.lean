import Formal.SHIGURE.Part5.Diagnostics.AddChain

/-!
# 定理16.22　三角形追加の強変形収縮

§16.8 のセル系 `K`、辺 `e` と任意の可換係数環 `Λ` から式(16.22a)を構成する。

## Implementation notes

新頂点と新辺 `b` はそれぞれ `none` と `some none` で識別できる。
端点で場合分けするとループで始点と終点を区別できないため、追加したセルの名前に
よってホモトピーの基底像を指定し、`Finsupp.linearCombination` で全鎖に延長する。
-/

open Finsupp (single linearCombination linearCombination_single)
universe u w

noncomputable section
namespace SHIGURE.Diagnostic.Deformation.Addition
variable {K : Cells.{u}} (e : K.E) (Λ : Type w) [CommRing Λ]

local notation "L" => cells (K := K) e

/-- 定理16.22 の三角形追加で新頂点を辺 `c` に送るホモトピーの頂点成分。 -/
def h₀ : ((L).V →₀ Λ) →ₗ[Λ] ((L).E →₀ Λ) :=
  linearCombination Λ fun | none => single none 1 | some _ => 0

/-- 定理16.22 の三角形追加で辺 `b` を新面に送るホモトピーの辺成分。 -/
def h₁ : ((L).E →₀ Λ) →ₗ[Λ] ((L).F →₀ Λ) :=
  linearCombination Λ fun | some none => single none 1 | _ => 0

/-- 定理16.22 の `h₀` の基底公式。指定辺の始点を含む全旧頂点で零となる。 -/
theorem h₀_single (x : Option K.V) :
    h₀ (K := K) e Λ (single x 1) = match x with
      | none => single none 1
      | some _ => 0 := by
  cases x <;> simp only [h₀, linearCombination_single, one_smul]

/-- 定理16.22 の `h₁` の基底公式。指定辺がループでも `c` と `b` を区別する。 -/
theorem h₁_single (x : Option (Option K.E)) :
    h₁ (K := K) e Λ (single x 1) = match x with
      | some none => single none 1
      | _ => 0 := by
  rcases x with _ | (_ | a) <;> simp only [h₁, linearCombination_single, one_smul]

local notation "R" => r (K := K) e Λ
local notation "S" => s (K := K) e Λ
local notation "H₀" => h₀ (K := K) e Λ
local notation "H₁" => h₁ (K := K) e Λ

/-- 式(16.22a)の辺の計算。§16.8 の任意の辺への追加で `b - e` の二項を復元する。 -/
private theorem hom_edge (x : (L).E) :
    single x 1 - (S).e ((R).e (single x 1)) =
      (L).boundary2 Λ (H₁ (single x 1)) + H₀ ((L).boundary1 Λ (single x 1)) := by
  change Option (Option K.E) at x
  rw [r_e, h₁_single, Cells.boundary1_single, map_sub, h₀_single, h₀_single]
  rcases x with _ | (_ | a)
  · simp only [map_zero, sub_zero, zero_add]
    exact (sub_zero (single (α := (L).E) none (1 : Λ))).symm
  · simp only [s_e, Cells.boundary2_single]
    have cancel (b d c : (L).E →₀ Λ) : b - d = c - d + b + (0 - c) := by
      rw [zero_sub, ← sub_eq_add_neg, sub_add_eq_add_sub, sub_right_comm, add_sub_cancel_left]
    exact cancel (single (some none) 1) (single (some (some e)) 1) (single none 1)
  · simp only [s_e, map_zero, sub_self]
    change (0 : (L).E →₀ Λ) = 0 + (0 - 0)
    rw [sub_self, add_zero]

/-- 定理16.22 の三角形追加に対する強変形収縮。§16.8 の辺と任意の可換環で
式(16.22a)を三つの次数すべての鎖について与える。 -/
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
    exact r_e (K := K) e Λ (some (some x))
  rs₂ := on_basis ((R).f.comp (S).f) LinearMap.id fun x => by
    rw [LinearMap.comp_apply, s_f]
    exact r_f (K := K) e Λ (some x)
  hom₀ := on_basis (LinearMap.id - (S).v.comp (R).v) (((L).boundary1 Λ).comp H₀) fun x => by
    change Option K.V at x
    cases x <;> simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      r_v, s_v, h₀_single, Cells.boundary1_single, sub_self, map_zero]
    rfl
  hom₁ := on_basis (LinearMap.id - (S).e.comp (R).e)
    (((L).boundary2 Λ).comp H₁ + (H₀).comp ((L).boundary1 Λ)) (hom_edge (K := K) e Λ)
  hom₂ := on_basis (LinearMap.id - (S).f.comp (R).f) ((H₁).comp ((L).boundary2 Λ)) fun x => by
    have cancel (y : (L).F →₀ Λ) : y = 0 - 0 + y := by rw [sub_self, zero_add]
    change Option K.F at x
    cases x <;> simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      r_f, s_f, Cells.boundary2_single, map_add, map_sub, h₁_single, sub_self, map_zero,
      sub_zero]
    · exact cancel (single none 1)
    · exact cancel 0

end SHIGURE.Diagnostic.Deformation.Addition
