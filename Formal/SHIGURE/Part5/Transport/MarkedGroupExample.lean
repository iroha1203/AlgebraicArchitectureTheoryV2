import Mathlib.Algebra.Group.Subgroup.Ker
import Formal.SHIGURE.Part5.Transport.MarkedAut
import Formal.SHIGURE.Part5.Transport.MarkedExample

/-!
# 定義15.7 と例15.9　変更の対と適合条件

## Implementation notes

三点上の置換を端点の自己同型に持ち上げ、そのまま中心化群と像の自己同型群の計算を行う。
-/

open CategoryTheory CategoryTheory.Idempotents

universe v u
noncomputable section
namespace SHIGURE.Transport.Normalization
namespace Marked.Triple

/-- 例15.9 の置換は二度で恒等に戻る。 -/
theorem swap_twice : swap ≫ swap = 𝟙 zero := by
  apply hom_ext
  change (fun x : Fin 3 => (show Fin 3 → Fin 3 from swap.f)
    ((show Fin 3 → Fin 3 from swap.f) x)) = id
  exact funext (by decide)

/-- 例15.9 の中心化群にある置換 τ。 -/
def tau : central zero :=
  (centralEquiv zero).symm ⟨swap, swap, swap_twice, swap_twice⟩

/-- 例15.9 の置換の計算。 -/
theorem tau_hom : tau.val.hom = swap.f := rfl

/-- 例15.9 の同時交換は元の比較を保つ。 -/
theorem both : (tau, tau) ∈ compatible comparison := by
  rw [mem_compatible]
  exact congrArg (fun f : zero ⟶ zero => f.f)
    ((Category.comp_id swap).trans (Category.id_comp swap).symm)

/-- 例15.9 の片側だけの交換は元の比較を保たない。 -/
theorem fails : (tau, 1) ∉ compatible comparison := by
  rw [mem_compatible]
  exact fun h => incompatible (hom_ext h)

/-- 例15.9 の片側だけの交換も像では恒等になる。 -/
theorem in_kernel : (tau, 1) ∈ (project comparison).ker := by
  rw [MonoidHom.mem_ker]
  exact Prod.ext (Iso.ext (Karoubi.hom_ext _ _ rfl)) (Iso.ext (Karoubi.hom_ext _ _ rfl))

/-- 例15.9 の片側だけの交換は像の比較を保つ。 -/
theorem after_project : project comparison (tau, 1) ∈ observed comparison :=
  (MonoidHom.mem_ker.mp in_kernel).symm ▸ (observed comparison).one_mem

end Marked.Triple

end SHIGURE.Transport.Normalization
