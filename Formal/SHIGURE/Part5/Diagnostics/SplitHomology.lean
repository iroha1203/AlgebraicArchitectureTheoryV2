import Formal.SHIGURE.Part5.Diagnostics.SplitLabel

/-!
# 定理16.25　Law 値成分ごとのコホモロジーへの分解

## Implementation notes

定義16.1 の微分は他のラベルを参照しないため、一元集合からラベル族への零延長は
複体の射になる。命題16.2 のラベル制限との合成を複体で計算し、コホモロジー関手の
加法性で有限直和の分解を全次数に移す。各次数の閉元から代表を選ぶ方法では
代表の選択によらないことを別途示す必要がある。
-/

open CategoryTheory HomologicalComplex
universe u v i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing.Area

variable {K : Cells.{u}} {T : Type v} {I : Type i}
  (P : Area K T I) (k : Type r) [Field k]

open scoped Classical

/-- 定理16.25 の成分包含用。定義16.1 の可視セル上の関数を他のラベルで零に延長する。 -/
private def pad (S : I → Type u) (l : I) :
    (∀ j : ({l} : Set I), S j.val → k) →ₗ[k] (∀ j, S j → k) :=
  LinearMap.pi fun j => if h : j = l then
    LinearMap.proj (φ := fun a : ({l} : Set I) => S a.val → k) ⟨j,h⟩ else 0

/-- 定理16.25 の成分包含用。定義16.1 のラベルごとの線形写像は零延長と可換。 -/
private theorem pad_comm {S D : I → Type u} (d : ∀ j, (S j → k) →ₗ[k] (D j → k))
    (l : I) (x : ∀ j : ({l} : Set I), S j.val → k) (j : I) :
    d j (pad k S l x j) = pad k D l (fun a => d a.val (x a)) j := by
  by_cases h : j = l
  · simp only [pad, LinearMap.pi_apply, dif_pos h, LinearMap.proj_apply]
  · simp only [pad, LinearMap.pi_apply, dif_neg h, LinearMap.zero_apply, map_zero]

/-- 定理16.25 の単一成分からの包含。体と可視セル系は §16.9 の入力を使う。 -/
private def embedShort (l : I) :
    Family.short (P.single l).cells k ⟶ Family.short P.cells k where
  τ₁ := ModuleCat.ofHom (pad k (fun j => (P.cells j).V) l)
  τ₂ := ModuleCat.ofHom (pad k (fun j => (P.cells j).E) l)
  τ₃ := ModuleCat.ofHom (pad k (fun j => (P.cells j).F) l)
  comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun j =>
    pad_comm k (fun a => (P.cells a).d0 k) l x j)
  comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun j =>
    pad_comm k (fun a => (P.cells a).d1 k) l x j)

/-- 定理16.25 の射影に対応する包含を定義16.1 の三項から全次数へ延長する。 -/
private def embed (l : I) : (P.single l).complex k ⟶ P.complex k :=
  Three.map (P.embedShort k l)

/-- 定理16.25 の零延長の対角成分。定義16.1 の同じラベルで評価する。 -/
private theorem pad_same (S : I → Type u) (l : I)
    (x : ∀ j : ({l} : Set I), S j.val → k) (a : ({l} : Set I)) :
    pad k S l x a.val = x a := by
  simp only [pad, LinearMap.pi_apply, dif_pos (show a.val = l from a.property),
    LinearMap.proj_apply]

/-- 定理16.25 の零延長の非対角成分。異なるラベルには値を移さない。 -/
private theorem pad_other (S : I → Type u) {l j : I} (h : l ≠ j)
    (x : ∀ a : ({l} : Set I), S a.val → k) (a : ({j} : Set I)) :
    pad k S l x a.val = 0 := by
  have ha : a.val ≠ l := fun e => h (e.symm.trans a.property)
  simp only [pad, LinearMap.pi_apply, dif_neg ha, LinearMap.zero_apply]

/-- 定理16.25 の同一ラベルでの包含と射影。§16.9 の三種類の可視セルで確認する。 -/
private theorem embed_select (l : I) : P.embed k l ≫ P.select k l = 𝟙 _ := by
  apply Three.hom_ext <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro x
  · exact funext (pad_same k (fun j => (P.cells j).V) l x)
  · exact funext (pad_same k (fun j => (P.cells j).E) l x)
  · exact funext (pad_same k (fun j => (P.cells j).F) l x)

/-- 定理16.25 の相異なるラベルでの包含と射影。§16.9 の三種類の可視セルで確認する。 -/
private theorem embed_select_of_ne {l j : I} (h : l ≠ j) :
    P.embed k l ≫ P.select k j = 0 := by
  apply Three.hom_ext <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro x
  · exact funext (pad_other k (fun a => (P.cells a).V) h x)
  · exact funext (pad_other k (fun a => (P.cells a).E) h x)
  · exact funext (pad_other k (fun a => (P.cells a).F) h x)

/-- 定理16.25 の成分分解用。定義16.1 の全ラベルに射影すると複体の自己射が定まる。 -/
private theorem select_ext {f g : P.complex k ⟶ P.complex k}
    (h : ∀ l, f ≫ P.select k l = g ≫ P.select k l) : f = g := by
  apply Three.hom_ext <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro x
  · exact funext fun l =>
      congrFun (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (h l) 0) x) ⟨l,rfl⟩
  · exact funext fun l =>
      congrFun (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (h l) 1) x) ⟨l,rfl⟩
  · exact funext fun l =>
      congrFun (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (h l) 2) x) ⟨l,rfl⟩

/-- 定理16.25 の有限直和の恒等射。有限ラベルの列挙を使って各成分を加える。 -/
private theorem sum_select_embed [Fintype I] :
    ∑ l, P.select k l ≫ P.embed k l = 𝟙 _ := by
  apply P.select_ext k
  intro j
  rw [Preadditive.sum_comp, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Category.assoc, embed_select, Category.comp_id, Category.id_comp]
  · intro l _ h
    rw [Category.assoc, embed_select_of_ne _ _ h, Limits.comp_zero]

/-- 定理16.25 の成分分解用。有限直和の恒等射を加法的なコホモロジー関手で移す。 -/
private theorem sum_embed_coord [Fintype I] (n : ℤ) (x : (P.complex k).homology n) :
    ∑ l, (homologyMap (P.embed k l) n).hom (P.coord k n l x) = x := by
  have h := congrArg (fun f => (homologyFunctor _ _ n).map f) (P.sum_select_embed k)
  simp only [Functor.map_sum] at h
  simp only [homologyFunctor_map, homologyMap_comp, homologyMap_id] at h
  have e := congrArg (fun f => f.hom x) h
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply] at e
  exact e

/-- 定理16.25 の有限直和の補題。§16.9 の体上で、定義16.1 の有限ラベル族の
コホモロジーを、命題16.2 の制限によって各成分のコホモロジーの組と同定する。 -/
theorem coord_bijective (n : ℤ) [Finite I] :
    Function.Bijective (LinearMap.pi (P.coord k n)) := by
  letI := Fintype.ofFinite I
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y => ∑ l, (homologyMap (P.embed k l) n).hom (y l), P.sum_embed_coord k n, ?_⟩
  intro y
  funext j
  rw [LinearMap.pi_apply, map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · have h := congrArg (fun f => homologyMap f n) (P.embed_select k j)
    simp only [homologyMap_comp, homologyMap_id] at h
    exact ConcreteCategory.congr_hom h (y j)
  · intro l _ hl
    have h := congrArg (fun f => homologyMap f n) (P.embed_select_of_ne k hl)
    simp only [homologyMap_comp, homologyMap_zero] at h
    exact ConcreteCategory.congr_hom h (y l)

end SHIGURE.Diagnostic.Gluing.Area
