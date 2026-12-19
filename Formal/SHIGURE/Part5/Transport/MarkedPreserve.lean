import Formal.SHIGURE.Part5.Transport.MarkedAut
import Formal.SHIGURE.Part5.Transport.LiftReflection

/-!
# 定義15.7 の保存と定理15.8 の比較への適用

## Implementation notes

構成15.6 の比較を固定する。中心化群の元を `centralEquiv` で端点の自己同型に戻し、
適合条件を矢印圏の可換正方形として正規化する。これにより保存を別途仮定せず、
定理15.8 の制限準同型と同じ核を §15.5 の群切断に使える。
-/

open CategoryTheory

universe v u
noncomputable section
namespace SHIGURE.Transport.Normalization.Marked

variable {C : Type u} [Category.{v} C] (P : Comparison C)

/-- 定義15.7 の保存。Γ の比較式から構成15.6 の変更を作り、正規化後の可換式を得る。 -/
theorem map_project_le_observed : (compatible P).map (project P) ≤ observed P := by
  rintro _ ⟨g, hg, rfl⟩
  let sq : P ⟶ P := Arrow.homMk (centralEquiv P.left g.1).hom (centralEquiv P.right g.2).hom
    (hom_ext ((mem_compatible P g).mp hg))
  exact (mem_observed P _).mpr (Arrow.w ((normalize C).map sq))

/-- 定義15.7 の保存から得る Γ から Δ への制限準同型。§15.5 の全射性は不要。 -/
def projectCompatible : compatible P →* observed P :=
  Lifting.restricted (project P) (compatible P) (observed P) (map_project_le_observed P)

/-- 定義15.7 の適合変更を制限準同型で写した結果を両端の自己同型の対として読む。 -/
theorem projectCompatible_apply (g : compatible P) :
    (projectCompatible P g : Q P) = project P g :=
  Lifting.restricted_apply _ _ _ (map_project_le_observed P) g

/-- 定理15.8 の右作用に使う核 L を定義15.7 の制限準同型の核と同定する。 -/
theorem projectCompatible_ker :
    (projectCompatible P).ker = Lifting.kernel (project P) (compatible P) :=
  Lifting.restricted_ker _ _ _ (map_project_le_observed P)

/-- 定理15.8 を定義15.7 に適用した反映条件。構成15.6 の正規化後の比較式から
元の比較式が従うことを、保存と一般の反映定理により核と像で判定する。 -/
theorem reflection_iff :
    (∀ g : G P, (project P g).1.hom ≫ compress P.hom = compress P.hom ≫ (project P g).2.hom →
      g.1.val.hom ≫ P.hom.f = P.hom.f ≫ g.2.val.hom) ↔
    (project P).ker ≤ compatible P ∧
      (compatible P).map (project P) = observed P ⊓ (project P).range := by
  rw [← Lifting.comap_eq_iff]
  change (observed P).comap (project P) ≤ compatible P ↔ _
  exact ⟨fun h => le_antisymm h (Subgroup.map_le_iff_le_comap.mp (map_project_le_observed P)),
    le_of_eq⟩

/-- 定理15.8 で指定された Δ の元について、定義15.7 の保存で得た制限準同型に
よる持ち上げの存在を Γ の像への所属で判定する。 -/
theorem exists_projectCompatible_eq_iff (δ : observed P) :
    (∃ g, projectCompatible P g = δ) ↔ (δ : Q P) ∈ (compatible P).map (project P) :=
  (Lifting.exists_restricted_eq_iff_nonempty_fiber _ _ _ (map_project_le_observed P) δ).trans
    (Lifting.nonempty_fiber_iff_mem_map _ _ _)

end SHIGURE.Transport.Normalization.Marked
