import Formal.SHIGURE.Part5.Diagnostics.DeformChain
import Formal.SHIGURE.Part5.Diagnostics.DivideCells

/-!
# 定理16.22　辺分割と再三角形化の鎖写像 s

§16.8 のセル系 `K`、分割する辺 `e`、任意の可換係数環 `Λ` を用いる。
式(16.22a)と支持の検証に向けて、各次数の基底像を与える。

## Implementation notes

同じ面に辺が繰り返し現れるので、面ごとに一つだけ追加面を選ぶことはできない。
各位置で出現があればその追加面、なければ零を取り、定義16.1 の三辺の符号で
合計する。各位置の相殺を先に示し、基底像を `Finsupp.linearCombination` で延長する。
-/

open Finsupp (single)
open scoped Classical
universe u w

noncomputable section
namespace SHIGURE.Diagnostic.Deformation.Division
variable {K : Cells.{u}} (e : K.E) (Λ : Type w) [CommRing Λ]

local notation "L" => cells (K := K) e

/-- 定理16.22 の `s` に用いる各位置の追加面。符号は三辺を合計する際に付ける。 -/
def extra (g : K.F) (i : Fin 3) : (L).F →₀ Λ :=
  if h : side K g i = e then single (.inr ⟨(g,i),h⟩) 1 else 0

/-- 定理16.22 の出現条件を満たす位置では `extra` は対応する追加面の基底となる。 -/
theorem extra_of_eq (g : K.F) (i : Fin 3) (h : side K g i = e) :
    extra e Λ g i = single (.inr ⟨(g,i),h⟩) 1 := dif_pos h

/-- 定理16.22 の分割対象と異なる位置では `extra` の寄与はない。 -/
theorem extra_of_ne (g : K.F) (i : Fin 3) (h : side K g i ≠ e) :
    extra e Λ g i = 0 := dif_neg h

/-- 定理16.22 の `s` の辺の基底表。指定辺だけを新しい二辺の和に送る。 -/
private def imageEdge (x : K.E) : (L).E →₀ Λ :=
  if h : x = e then single none 1 + single (some none) 1
  else single (some (some (.inl ⟨x,h⟩))) 1

/-- 定理16.22 の辺の可換式。新頂点の項は両端点が等しくても相殺する。 -/
private theorem boundary_imageEdge (x : K.E) :
    (L).boundary1 Λ (imageEdge e Λ x) = single (some (K.t x)) 1 - single (some (K.s x)) 1 := by
  by_cases h : x = e
  · subst x
    rw [imageEdge, dif_pos rfl, map_add, Cells.boundary1_single, Cells.boundary1_single]
    exact (add_comm _ _).trans (sub_add_sub_cancel _ _ _)
  · rw [imageEdge, dif_neg h, Cells.boundary1_single]
    rfl

/-- 定理16.22 の各位置での相殺。分割対象の出現なら `dₒ + ∂tₒ = c + b` となる。 -/
private theorem link_add_boundary_extra (g : K.F) (i : Fin 3) :
    single (α := (L).E) (some (some (link e g i))) (1 : Λ) + (L).boundary2 Λ (extra e Λ g i) =
      imageEdge e Λ (side K g i) := by
  by_cases h : side K g i = e
  · rw [link_of_eq e g i h, extra_of_eq e Λ g i h, Cells.boundary2_single,
      imageEdge, dif_pos h, ← add_assoc]
    exact congrArg (· + single (α := (L).E) (some none) (1 : Λ))
      ((add_comm _ _).trans (sub_add_cancel _ _))
  · rw [link_of_ne e g i h, extra_of_ne e Λ g i h, map_zero, add_zero, imageEdge, dif_neg h]

/-- 定理16.22 の `s` の面の基底表。三辺の符号は §16.8 の順に取る。 -/
private def imageFace (g : K.F) : (L).F →₀ Λ :=
  single (.inl g) 1 + (extra e Λ g 0 - extra e Λ g 1 + extra e Λ g 2)

/-- 定理16.22 の面の可換式。三つの位置の相殺を符号つきで合わせる。 -/
private theorem boundary_imageFace (g : K.F) :
    (L).boundary2 Λ (imageFace e Λ g) =
      imageEdge e Λ (K.e01 g) - imageEdge e Λ (K.e02 g) + imageEdge e Λ (K.e12 g) := by
  rw [imageFace, map_add, Cells.boundary2_single, map_add, map_sub,
    add_add_add_comm, ← add_sub_add_comm]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (link_add_boundary_extra e Λ g 0) (link_add_boundary_extra e Λ g 1))
    (link_add_boundary_extra e Λ g 2)

/-- 定理16.22 の辺分割で任意の可換環上の鎖を再三角形化後の鎖へ送る写像。 -/
def s : Chain K (cells (K := K) e) Λ :=
  liftChain (fun x => single (some x) 1) (imageEdge e Λ) (imageFace e Λ)
    (boundary_imageEdge e Λ) (boundary_imageFace e Λ)

/-- 定理16.22 の `s` の頂点公式。分割する辺の端点を含む旧頂点を保持する。 -/
theorem s_v (x : K.V) :
    (s (K := K) e Λ).v (single x 1) = single (some x) 1 := by
  rw [s, (liftChain_apply _ _ _ _ _).1]

/-- 定理16.22 の `s` の辺公式。面に出現しない辺も同じ二辺に分割する。 -/
theorem s_e (x : K.E) :
    (s (K := K) e Λ).e (single x 1) =
      if h : x = e then single none 1 + single (some none) 1
      else single (some (some (.inl ⟨x,h⟩))) 1 := by
  rw [s, (liftChain_apply _ _ _ _ _).2.1, imageEdge]

/-- 定理16.22 の `s` の面公式。重複した出現にも各位置の符号を適用する。 -/
theorem s_f (g : K.F) :
    (s (K := K) e Λ).f (single g 1) =
      single (.inl g) 1 + (extra e Λ g 0 - extra e Λ g 1 + extra e Λ g 2) := by
  rw [s, (liftChain_apply _ _ _ _ _).2.2, imageFace]

end SHIGURE.Diagnostic.Deformation.Division
