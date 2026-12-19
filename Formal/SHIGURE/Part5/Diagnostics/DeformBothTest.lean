import Formal.SHIGURE.Part5.Diagnostics.DeformBoth
import Formal.SHIGURE.Part5.Diagnostics.DivideTest

/-!
# 定理16.22　往復式のループでの検査

## Implementation notes

同じ鎖写像の組に対して、恒等収縮が与えるホモトピーと同じ面を非零で取る指定を比較する。
-/

universe u r
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M : Cells.{u}} {Λ : Type r} [CommRing Λ]

open Example Finsupp

/-- 定理16.22 の往復式のうち、逆向きにした恒等収縮の面の式を検査する。 -/
theorem loop_both :
    let d := (Strong.ident loop ℤ).both.symm
    let x : loop.F →₀ ℤ := single () 1
    x - d.inv.f (d.hom.f x) = d.left.h₁ (loop.boundary2 ℤ x) :=
  (Strong.ident loop ℤ).both.symm.left.hom₂ _

/-- 定理16.22 の往復に恒等射を使うと、辺を非零の面に送ることはできない。 -/
theorem loop_trip_failure (t : RoundTrip (Chain.ident loop ℤ) (Chain.ident loop ℤ)) :
    t.h₁ (single () 1) ≠ single () 1 := by
  intro h
  have e := t.hom₂ (single () 1)
  rw [Cells.boundary2_single] at e
  change single () (1 : ℤ) - single () 1 =
    t.h₁ (single (α := loop.E) () 1 - single (α := loop.E) () 1 + single (α := loop.E) () 1) at e
  simp only [sub_self,zero_add,h] at e
  exact one_ne_zero (single_eq_zero.mp e.symm)

end SHIGURE.Diagnostic.Deformation
