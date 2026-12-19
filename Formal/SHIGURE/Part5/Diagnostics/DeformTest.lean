import Formal.SHIGURE.Part5.Diagnostics.DeformChain
import Formal.SHIGURE.Part5.Diagnostics.CellExample

/-!
# 定理16.22　ループ上の収縮の検査

## Implementation notes

同一辺の三回の出現で面の微分は消えない。左逆の検査だけではホモトピーが決まらないため、端点差の消えるループで辺の基底を面の基底に送る非零の指定と恒等収縮を比較する。
-/

open Finsupp
universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M : Cells.{u}} {Λ : Type w} [CommRing Λ]

open Example

/-- 定理16.22 の長さ零の列で、面をもとの面に戻す。 -/
theorem loop_return :
    let d := Strong.ident loop ℤ
    d.r.f (d.s.f (single () 1)) = single () 1 :=
  (Strong.ident loop ℤ).rs₂ _

/-- 定理16.22 の同じ系で、恒等鎖写像を保ちつつ辺を面に送るとホモトピー式が破れる。 -/
theorem loop_failure (d : Strong loop loop ℤ) (hr : d.r = Chain.ident loop ℤ)
    (hs : d.s = Chain.ident loop ℤ) :
    d.h₁ (single () 1) ≠ single () 1 := by
  intro h
  have e := d.hom₂ (single () 1)
  rw [hr,hs,Cells.boundary2_single] at e
  change single () (1 : ℤ) - single () 1 =
    d.h₁ (single (α := loop.E) () 1 - single (α := loop.E) () 1 + single (α := loop.E) () 1) at e
  simp only [sub_self,zero_add,h] at e
  exact one_ne_zero (single_eq_zero.mp e.symm)

end SHIGURE.Diagnostic.Deformation
