import Formal.SHIGURE.Part5.Diagnostics.FamilyMap

/-!
# 命題16.2　共通ラベルへの制限と比較の可換性

## Implementation notes

定義16.1 の可視セル系の族を `K`、診断係数環を `Λ` とする。命題16.2 の共通ラベル
部分集合への制限は、包含写像に沿う再添字付けである。各次数で選択した座標を
取り出せばよいので、直和表示への変換に必要な有限性を課さずに `Family.complex`
の依存関数表示を使う。添字とその部分型は同じ宇宙に属し、両側の加群を同じ圏で
扱える。一般の添字写像でも二つの微分は各座標に作用するので同じ証明が使える。
-/

open CategoryTheory

universe u v w

noncomputable section

namespace SHIGURE.Diagnostic.Family

variable {I J H : Type u} (K : I → Cells.{v}) (Λ : Type w) [CommRing Λ]

/-- 命題16.2 の制限に使う短複体の射。定義16.1 の両微分は `f j` の座標だけで決まる。 -/
private def shortReindex (f : J → I) : short K Λ ⟶ short (K ∘ f) Λ where
  τ₁ := ModuleCat.ofHom (LinearMap.pi fun j => LinearMap.proj (f j))
  τ₂ := ModuleCat.ofHom (LinearMap.pi fun j => LinearMap.proj (f j))
  τ₃ := ModuleCat.ofHom (LinearMap.pi fun j => LinearMap.proj (f j))
  comm₁₂ := rfl
  comm₂₃ := rfl

/-- 命題16.2 の制限のため、定義16.1 の族を任意の添字写像 `f` に沿って引き戻す。 -/
def reindex (f : J → I) : complex K Λ ⟶ complex (K ∘ f) Λ :=
  Three.map (shortReindex K Λ f)

/-- 命題16.2 の `reindex` が定義16.1 の頂点関数から選ぶ座標。 -/
theorem reindex_f_zero_apply (f : J → I) (x : C0 K Λ) (j : J) :
    (reindex K Λ f).f 0 x j = x (f j) := rfl

/-- 命題16.2 の `reindex` が定義16.1 の辺関数から選ぶ座標。 -/
theorem reindex_f_one_apply (f : J → I) (x : C1 K Λ) (j : J) :
    (reindex K Λ f).f 1 x j = x (f j) := rfl

/-- 命題16.2 の `reindex` が定義16.1 の面関数から選ぶ座標。 -/
theorem reindex_f_two_apply (f : J → I) (x : C2 K Λ) (j : J) :
    (reindex K Λ f).f 2 x j = x (f j) := rfl

/-- 命題16.2 の制限の単位則。元のラベルを保つ `reindex` は恒等射になる。 -/
theorem reindex_id : reindex K Λ id = 𝟙 (complex K Λ) :=
  Three.hom_ext rfl rfl rfl

/-- 命題16.2 の制限を二段階で行うときの `reindex` の合成則。 -/
theorem reindex_comp (f : J → I) (g : H → J) :
    reindex K Λ (f ∘ g) = reindex K Λ f ≫ reindex (K ∘ f) Λ g :=
  Three.hom_ext rfl rfl rfl

/-- 命題16.2 の共通ラベル部分集合 `B` への制限。包含に沿って座標を取り出す。 -/
def restrictLabels (B : Set I) : complex K Λ ⟶ complex (fun b : B => K b.val) Λ :=
  reindex K Λ (fun b : B => b.val)

/-- 命題16.2 の `restrictLabels` は `B` に属する各ラベルの頂点関数を保つ。 -/
theorem restrictLabels_f_zero_apply (B : Set I) (x : C0 K Λ) (b : B) :
    (restrictLabels K Λ B).f 0 x b = x b.val :=
  reindex_f_zero_apply K Λ (fun b : B => b.val) x b

/-- 命題16.2 の `restrictLabels` は `B` に属する各ラベルの辺関数を保つ。 -/
theorem restrictLabels_f_one_apply (B : Set I) (x : C1 K Λ) (b : B) :
    (restrictLabels K Λ B).f 1 x b = x b.val :=
  reindex_f_one_apply K Λ (fun b : B => b.val) x b

/-- 命題16.2 の `restrictLabels` は `B` に属する各ラベルの面関数を保つ。 -/
theorem restrictLabels_f_two_apply (B : Set I) (x : C2 K Λ) (b : B) :
    (restrictLabels K Λ B).f 2 x b = x b.val :=
  reindex_f_two_apply K Λ (fun b : B => b.val) x b

variable {K Λ} {K' : I → Cells.{v}} (φ : ∀ i, (K i).short Λ ⟶ (K' i).short Λ)

/-- 命題16.2 の可換性を示す補題。ラベルごとの比較 `φ` をまとめた射は
任意の添字写像に沿う `reindex` と可換する。 -/
theorem map_reindex (f : J → I) :
    map φ ≫ reindex K' Λ f = reindex K Λ f ≫ map (fun j => φ (f j)) :=
  Three.hom_ext rfl rfl rfl

/-- 命題16.2 のラベル制限。可視セル上の比較から得た各成分 `φ` と
共通ラベル部分集合 `B` について、比較の後で制限しても制限後の比較に一致する。 -/
theorem map_restrictLabels (B : Set I) :
    map φ ≫ restrictLabels K' Λ B =
      restrictLabels K Λ B ≫ map (fun b : B => φ b.val) :=
  map_reindex φ (fun b : B => b.val)

end SHIGURE.Diagnostic.Family
