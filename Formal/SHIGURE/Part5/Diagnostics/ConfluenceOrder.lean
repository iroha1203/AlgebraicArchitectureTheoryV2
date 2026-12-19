import Formal.SHIGURE.Part5.Diagnostics.GlueRow
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# 命題16.10　合流順序によらない比較

## Implementation notes

和集合へ至る各段階で一つの元のブロックを追うと、領域の包含の列が得られる。
包含の証明だけでは中間の領域が失われるので、包含順序の圏で `Quiver.Path` に
各段階を記録する。各包含に対するコチェイン複体の制限を逆順に合成し、
両端の包含に対する制限と比較する。これにより長さの異なる合流順序も比較できる。
-/

open CategoryTheory

noncomputable section
namespace SHIGURE.Diagnostic.Gluing.Area

variable {K : Cells} {T I : Type*} (P : Area K T I) (Λ : Type*) [CommRing Λ]
    {A B C D : Set T}

/-- 命題16.10 の合流を一度も行わない場合。定義16.1 の各可視セルの恒等対応から
定理16.24 の自己制限が恒等射であることを得る。 -/
theorem res_self (A : Set T) :
    P.res Λ (Set.Subset.refl A) = 𝟙 ((P.part A).complex Λ) := by
  rw [res_eq, map_eq]
  refine Eq.trans ?_ (Family.map_id (P.part A).cells Λ)
  apply congrArg Family.map
  funext l
  refine Eq.trans ?_ (CellMap.shortMap_identity ((P.part A).cells l) Λ)
  apply Input.shortMap_congr
  exact CellMap.visibleMap_identity (P.part A).mono _

/-- 命題16.10 の制限の推移性。合流に伴う二つの包含のもとで、定理16.24 の
制限は同じセルを読むため、直接の制限と一致する。 -/
theorem res_comp (h : A ⊆ B) (k : B ⊆ C) :
    P.res Λ k ≫ P.res Λ h = P.res Λ (h.trans k) := by
  rw [res_eq, res_eq, res_eq, ← map_comp]
  apply map_congr
  exact CellMap.identity_thenMap _

/-- 命題16.10 の二つの中間ブロックを経る比較。元の領域 `A` と合流後の領域 `D` を
固定すると、両者の間の任意の `B`, `C` に対して制限の正方形が可換になる。 -/
theorem res_comp_eq_res_comp (h : A ⊆ B) (k : B ⊆ D) (i : A ⊆ C) (j : C ⊆ D) :
    P.res Λ k ≫ P.res Λ h = P.res Λ j ≫ P.res Λ i := by
  rw [res_comp, res_comp]

/-- 命題16.10 の合流過程の比較。定義16.1 の係数環上、包含の列で指定された
各中間ブロックで定理16.24 の制限を取る。 -/
def resPath {A : Set T} : ∀ {B : Set T}, Quiver.Path A B →
    ((P.part B).complex Λ ⟶ (P.part A).complex Λ)
  | _, .nil => 𝟙 _
  | _, .cons p e => P.res Λ (leOfHom e) ≫ resPath p

/-- 命題16.10 の `resPath` の合成則。二つの連続する合流過程では、
最後の合流による制限から順に適用する。 -/
theorem resPath_comp (p : Quiver.Path A B) (q : Quiver.Path B C) :
    P.resPath Λ (p.comp q) = P.resPath Λ q ≫ P.resPath Λ p := by
  induction q with
  | nil => rw [Quiver.Path.comp_nil, resPath, Category.id_comp]
  | cons q e ih => rw [Quiver.Path.comp_cons, resPath, ih, resPath, Category.assoc]

/-- 命題16.10 の任意長の合流過程に沿った比較は、包含の列の両端を結ぶ
定理16.24 の一つの制限に一致する。 -/
theorem resPath_eq_res (p : Quiver.Path A B) :
    P.resPath Λ p = P.res Λ (leOfHom (composePath p)) := by
  induction p with
  | nil => exact (P.res_self Λ A).symm
  | cons p e ih => rw [resPath, ih, res_comp]

/-- 命題16.10 の合流順序独立性。元の領域 `A` と合流後の和集合 `B` が
同じなら、途中のブロックや合流回数が異なっても複体の比較は一致する。 -/
theorem resPath_eq (p q : Quiver.Path A B) : P.resPath Λ p = P.resPath Λ q := by
  rw [resPath_eq_res, resPath_eq_res]

end SHIGURE.Diagnostic.Gluing.Area
