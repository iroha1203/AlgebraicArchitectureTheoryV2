import Formal.SHIGURE.Part5.Diagnostics.BlockProduct

/-!
# 定理16.6　退化部分のチェイン

## Implementation notes

次数 1 の水平成分には混在面からの像だけを使う。像の原像は微分の値が指定された部分空間に属することの証明でだけ取り出す。
-/

open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の L₀ は垂直辺の端点差の像。 -/
abbrev L₀ := LinearMap.range (A m)

/-- 定理16.6 の L₁ の垂直・水平座標。 -/
abbrev L₁ := Ev m × LinearMap.range (B m)

/-- 定理16.6 の L₂ の垂直・混在座標。 -/
abbrev L₂ := Fv m × Fm m

/-- 定理16.6 の水平成分が B の像なら、微分は A の像に入る。 -/
theorem lower_mem (a : Ev m) (b : LinearMap.range (B m)) :
    A m a + B₀ m b.val ∈ L₀ m := by
  obtain ⟨y,hy⟩ := b.property
  refine ⟨a - D m y,?_⟩
  rw [map_sub, ← hy, eq_neg_of_add_eq_zero_left (AD_B₀B m y), sub_neg_eq_add]

/-- 定理16.6 の退化部分の辺から頂点への微分。 -/
def l₁ : L₁ m →ₗ[ℚ] L₀ m :=
  ((lower m).comp ((LinearMap.id : Ev m →ₗ[ℚ] Ev m).prodMap
    (LinearMap.range (B m)).subtype)).codRestrict (L₀ m) fun x => by
      change lower m (x.1,x.2.val) ∈ L₀ m
      rw [lower_blocks]
      exact lower_mem m _ _

/-- 定理16.6 の退化部分の面から辺への微分。 -/
def l₂ : L₂ m →ₗ[ℚ] L₁ m :=
  ((V m).coprod (D m)).prod ((B m).rangeRestrict.comp (LinearMap.snd ℚ _ _))

/-- 定理16.6 の退化部分の一次微分の値。 -/
theorem l₁_apply (x : L₁ m) : (l₁ m x).val = A m x.1 + B₀ m x.2.val :=
  lower_blocks m _ _

/-- 定理16.6 の退化部分の二次微分の垂直座標。 -/
theorem l₂_fst (x : L₂ m) : (l₂ m x).1 = V m x.1 + D m x.2 := rfl

/-- 定理16.6 の退化部分の二次微分の水平座標。 -/
theorem l₂_snd (x : L₂ m) : (l₂ m x).2.val = B m x.2 := rfl

/-- 定理16.6 の退化部分の一次微分は全射。 -/
theorem l₁_surjective : Function.Surjective (l₁ m) := by
  rintro ⟨v,a,rfl⟩
  refine ⟨(a,0),Subtype.ext ?_⟩
  rw [l₁_apply]
  simp

include hm in
/-- 定理16.6 の退化部分の二つの微分の合成は零。命題16.2 による垂直列の式を使う。 -/
theorem l₁_l₂ : (l₁ m).comp (l₂ m) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [LinearMap.comp_apply, l₁_apply, l₂_fst, l₂_snd, map_add, AV m hm, zero_add, AD_B₀B]
  rfl

end SHIGURE.Diagnostic.Image
