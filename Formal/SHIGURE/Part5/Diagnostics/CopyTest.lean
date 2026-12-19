import Formal.SHIGURE.Part5.Diagnostics.CopyBase
import Formal.SHIGURE.Part5.Diagnostics.CellExample

/-!
# 例16.23　同じループを三辺に取る面を複製する

## Implementation notes

一つの面を複製した系で、旧面と新面が区別され、同じ三辺に送られることを確かめる。二次の比較は二つの座標を一致させるため、面の差を検出するコチェインには届かない。
-/

open CategoryTheory HomologicalComplex Finsupp
universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Duplicate
open Deformation
variable {K : Cells.{u}} {X : Type u} [Finite X] {T : Type v}

open Example

/-- 例16.23 の実例で、二つの面の差は微分で消える。 -/
theorem loop_difference :
    (cells loop ()).boundary2 ℤ (single none 1 - single (some ()) 1) = 0 := by
  rw [map_sub,Cells.boundary2_single,Cells.boundary2_single]
  exact sub_self _

/-- 例16.23 の実例で、旧面と新面の値は縮約の引き戻し上で一致。 -/
theorem loop_equal (z : loop.F → ℤ) :
    let π := fun a : Option loop.F => a.getD ()
    (collapse loop π ℤ).pull.f 2 z none = (collapse loop π ℤ).pull.f 2 z (some ()) := by
  intro π
  rw [pull_apply,pull_apply]
  rfl

/-- 例16.23 の実例で、新面だけの指示関数は引き戻しの像に属さない。 -/
theorem loop_not_in_range :
    let π := fun a : Option loop.F => a.getD ()
    (fun a : Option loop.F => if a.isSome then (0 : ℤ) else 1) ∉
      LinearMap.range ((collapse loop π ℤ).pull.f 2).hom := by
  rintro π ⟨z,h⟩
  have e := loop_equal z
  change ((collapse loop π ℤ).pull.f 2).hom z none =
    ((collapse loop π ℤ).pull.f 2).hom z (some ()) at e
  rw [h] at e
  exact one_ne_zero e

/-- 例16.23 の実例で、一つの支持点を選ぶと二つの面が両方見える。 -/
theorem loop_seen :
    let t := test.value () true
    let B := (support supported ()).visible (mono supported_mono ()) {t}
    ∃ x y : B.F, x ≠ y := by
  intro t B
  have h : t ∈ supported.f () := by
    have h₀ : t ∈ Set.range (test.value ()) := ⟨true,rfl⟩
    exact ⟨⟨⟨h₀,h₀⟩,h₀,h₀⟩,h₀,h₀⟩
  exact ⟨⟨none,t,h,rfl⟩,⟨some (),t,h,rfl⟩,fun e => Option.some_ne_none () (congrArg Subtype.val e.symm)⟩

/-- 例16.23 の同じ系で、空集合を選ぶと新面も旧面も見えない。 -/
theorem loop_hidden :
    IsEmpty ((support supported ()).visible (mono supported_mono ()) ∅).F :=
  ⟨fun x => by obtain ⟨_,_,h⟩ := x.property; exact h⟩

end SHIGURE.Diagnostic.Duplicate
