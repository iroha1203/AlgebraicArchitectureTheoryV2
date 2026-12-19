import Formal.SHIGURE.Part5.Transport.MarkedImage
import Mathlib.Data.Fin.VecNotation

/-!
# 構成15.6　像では恒等になる変更

## Implementation notes

例15.9 の定値冪等射の三点集合で、比較を恒等に取る。恒等操作・定数観測の意味射は全写像であり、いずれも観測と操作を保つ。
-/

open CategoryTheory CategoryTheory.Idempotents

universe v u
noncomputable section
namespace SHIGURE.Transport.Normalization

namespace Marked.Triple

/-- 例15.9 の三点集合上の定値冪等射。 -/
def zero : Marked (Type) := ⟨⟨Fin 3, fun _ => 0, rfl⟩⟩

/-- 例15.9 の恒等操作と定数観測は三点間の任意の写像が保つ。 -/
theorem preserves (f : Fin 3 → Fin 3) (x : Fin 3) :
    f (id x) = id (f x) ∧ (fun _ : Fin 3 => ()) (f x) = (fun _ : Fin 3 => ()) x :=
  ⟨rfl, rfl⟩

/-- 例15.9 の 1 と 2 を交換する置換は定値冪等射と可換。 -/
def swap : zero ⟶ zero := ⟨show Fin 3 → Fin 3 from ![0,2,1], rfl⟩

/-- 例15.9 で 0 と 1 の交換は定値冪等射と可換でない。 -/
theorem not_commute :
    ¬ zero.point.p ≫ (show zero.point.X ⟶ zero.point.X from
      (show Fin 3 → Fin 3 from ![1,0,2])) =
        (show zero.point.X ⟶ zero.point.X from (show Fin 3 → Fin 3 from ![1,0,2])) ≫
          zero.point.p := by
  intro h
  exact (by decide : (1 : Fin 3) ≠ 0) (congrFun h (0 : Fin 3))

/-- 構成15.6 に渡す例15.9 の恒等比較。 -/
def comparison : Marked.Comparison (Type) := Arrow.mk (𝟙 zero)

/-- 例15.9 の二つの端点を同時に交換する変更。 -/
def changeBoth : comparison ⟶ comparison :=
  Arrow.homMk' swap swap ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- 構成15.6 の関手により例15.9 の同時交換は恒等変更に写る。 -/
theorem invisible : (Marked.normalize (Type)).map changeBoth = 𝟙 _ :=
  Arrow.hom_ext _ _ (Karoubi.hom_ext _ _ rfl) (Karoubi.hom_ext _ _ rfl)

/-- 例15.9 の恒等比較の片方だけを交換すると元の比較を保たない。 -/
theorem incompatible : swap ≫ 𝟙 zero ≠ 𝟙 zero ≫ 𝟙 zero := by
  rw [Category.comp_id, Category.id_comp]
  intro h
  exact (by decide : (2 : Fin 3) ≠ 1)
    (congrFun (congrArg (fun a : zero ⟶ zero => (show Fin 3 → Fin 3 from a.f)) h) 1)

end Marked.Triple

end SHIGURE.Transport.Normalization
