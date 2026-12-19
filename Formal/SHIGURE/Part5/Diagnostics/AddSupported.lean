import Formal.SHIGURE.Part5.Diagnostics.DeformSupport
import Formal.SHIGURE.Part5.Diagnostics.AddStrong

/-!
# 定理16.22　三角形追加の強変形収縮と支持

## Implementation notes

三角形追加の基底像は零か単一の基底で、後者では §16.8 の支持等式が使える。
零像に出力セルを割り当てると、旧面が空のときに収縮の面成分を扱えない。
そこで非零係数から出力セルを特定する。支持の face 単調性は部分系の微分を
定める段階で使うため、ここでは任意の支持について基底像の条件を示す。
-/

open Finsupp (single single_eq_of_ne)
universe u v w

namespace SHIGURE.Diagnostic.Deformation.Addition

/-- 定理16.22 の支持判定の補助。単一の基底像の非零係数からセル名を確定する。 -/
private theorem subset_single {Y : Type u} {T : Type v} {Λ : Type w} [CommRing Λ]
    (C : Y → Set T) {x y : Y} (h : (single x (1 : Λ)) y ≠ 0) : C x ⊆ C y := by
  by_cases he : y = x
  · rw [he]
  · exact (h (single_eq_of_ne he)).elim

variable {K : Cells.{u}} {T : Type v} (e : K.E) (Λ : Type w) [CommRing Λ] (U : Support K T)

/-- 定理16.22 の三角形追加で収縮が支持を保つこと。§16.8 の辺と支持、
任意の可換係数環に対し、新辺 `c` と新面の像は零なので支持条件を満たす。 -/
private theorem r_supported : (r (K := K) e Λ).Supported (support e U) U where
  v := by
    intro x y h
    rw [r_v] at h
    rcases x with _ | a
    · exact subset_single U.v (x := K.s e) h
    · exact subset_single U.v (x := a) h
  e := by
    intro x y h
    rw [r_e] at h
    rcases x with _ | (_ | a)
    · exact (h rfl).elim
    · exact subset_single U.e (x := e) h
    · exact subset_single U.e (x := a) h
  f := by
    intro x y h
    rw [r_f] at h
    rcases x with _ | g
    · exact (h rfl).elim
    · exact subset_single U.f (x := g) h

/-- 定理16.22 の三角形追加に対する式(16.22a)の支持条件。
§16.8 のセル系・辺・支持と任意の可換係数環から、両鎖写像とホモトピーの
基底像を任意の支持部分集合に制限するための包含を得る。 -/
theorem strong_supported : (strong (K := K) e Λ).Supported U (support e U) where
  r := r_supported e Λ U
  s := {
    v := keeps_of_single _ _ _ some (s_v (K := K) e Λ) (fun _ => Set.Subset.rfl)
    e := keeps_of_single _ _ _ (fun a => some (some a))
      (s_e (K := K) e Λ) (fun _ => Set.Subset.rfl)
    f := keeps_of_single _ _ _ some (s_f (K := K) e Λ) (fun _ => Set.Subset.rfl)
  }
  h₀ := by
    change Keeps _ _ (h₀ (K := K) e Λ)
    intro x y h
    rw [h₀_single] at h
    cases x
    · exact subset_single (support e U).e (x := none) h
    · exact (h rfl).elim
  h₁ := by
    change Keeps _ _ (h₁ (K := K) e Λ)
    intro x y h
    rw [h₁_single] at h
    rcases x with _ | (_ | a)
    · exact (h rfl).elim
    · exact subset_single (support e U).f (x := none) h
    · exact (h rfl).elim

end SHIGURE.Diagnostic.Deformation.Addition
