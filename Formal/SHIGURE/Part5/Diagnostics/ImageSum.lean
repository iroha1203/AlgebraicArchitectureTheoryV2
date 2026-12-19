import Formal.SHIGURE.Part5.Diagnostics.ImageApplication
import Formal.SHIGURE.Part5.Diagnostics.FamilySum

/-!
# §16.3　全ラベルの有限直和での比較の分解

## Implementation notes

例16.7 末尾の有限直和には定義16.1 の `Family.complex` を使い、
`Family.sumEquiv` の下で各射が `DirectSum.lmap` に対応することを示す。
直和上に別の複体を作ると命題16.2 の比較との同定が必要になるため、
短複体で構成16.5 の二つの射を作り、`Family.map` でまとめる。
支持制限後も同じ原始対応を各ラベルの可視セルへ制限する。
-/

open CategoryTheory
open scoped DirectSum
universe u v w y z
noncomputable section
namespace SHIGURE.Diagnostic

namespace Family
variable {I : Type u} {A B : I → Cells.{z}} {Λ : Type w} [CommRing Λ]
  (φ : ∀ i, (A i).short Λ ⟶ (B i).short Λ)

/-- 構成16.5 の ε に使う `Family.map` の補題。各ラベルの射が各次数で単射なら、
定義16.1 の三項では座標ごとに、他の次数では零延長により単射となる。 -/
theorem map_f_injective (h : ∀ i n, Function.Injective ((Three.map (φ i)).f n))
    (n : ℤ) : Function.Injective ((map φ).f n) := by
  by_cases h₀ : n = 0
  · subst n
    exact fun _ _ e => funext fun i => h i 0 (congrFun e i)
  by_cases h₁ : n = 1
  · subst n
    exact fun _ _ e => funext fun i => h i 1 (congrFun e i)
  by_cases h₂ : n = 2
  · subst n
    exact fun _ _ e => funext fun i => h i 2 (congrFun e i)
  apply (ModuleCat.mono_iff_injective _).mp
  exact (Three.isZero_X _ n h₀ h₁ h₂).mono _

variable [Finite I]

/-- §16.3 の有限直和の補題。定義16.1 の有限ラベルで `Family.map` の頂点成分を移す。 -/
theorem map_sum_zero (x : ⨁ i, ((A i).V → Λ)) :
    (map φ).f 0 (sumEquiv0 A Λ x) =
      sumEquiv0 B Λ (DirectSum.lmap (fun i => (φ i).τ₁.hom) x) := by
  funext i
  exact (DirectSum.lmap_apply (fun j => (φ j).τ₁.hom) x i).symm

/-- §16.3 の有限直和の補題。定義16.1 の有限ラベルで `Family.map` の辺成分を移す。 -/
theorem map_sum_one (x : ⨁ i, ((A i).E → Λ)) :
    (map φ).f 1 (sumEquiv1 A Λ x) =
      sumEquiv1 B Λ (DirectSum.lmap (fun i => (φ i).τ₂.hom) x) := by
  funext i
  exact (DirectSum.lmap_apply (fun j => (φ j).τ₂.hom) x i).symm

/-- §16.3 の有限直和の補題。定義16.1 の有限ラベルで `Family.map` の面成分を移す。 -/
theorem map_sum_two (x : ⨁ i, ((A i).F → Λ)) :
    (map φ).f 2 (sumEquiv2 A Λ x) =
      sumEquiv2 B Λ (DirectSum.lmap (fun i => (φ i).τ₃.hom) x) := by
  funext i
  exact (DirectSum.lmap_apply (fun j => (φ j).τ₃.hom) x i).symm

end Family

namespace Input
open Image

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {T : Type w} {U : Type y} {K M : Cells.{z}}
  (P : Input D K T) (Q : Input D M U) (m : CellMap K M)
  (ρ : T → U) (hq : Q.q = ρ ∘ P.q) (hm : m.Compatible)
  (hs : m.MapsSupport ρ P.support Q.support)

/-- 構成16.5 の順像係数のセル系を命題16.2 の同じ原始対応から各ラベルに作る。 -/
abbrev labelMiddle (a : Label D.value) : Cells.{z} :=
  middle (P.labelMap Q m ρ hq hs a) (P.labelMap_compatible Q m ρ hq hs hm a)

/-- 構成16.5 の η の短複体表示。命題16.2 の整合性を可視セルへ制限する。 -/
def etaBlock (a : Label D.value) :
    (Q.visible a).short ℚ ⟶ (P.labelMiddle Q m ρ hq hm hs a).short ℚ :=
  let k := P.labelMap Q m ρ hq hs a
  let hk := P.labelMap_compatible Q m ρ hq hs hm a
  (project k hk).shortMap ℚ (project_compatible k hk)

/-- 構成16.5 の ε の短複体表示。命題16.2 の整合性を可視セルへ制限する。 -/
def epsBlock (a : Label D.value) :
    (P.labelMiddle Q m ρ hq hm hs a).short ℚ ⟶ (P.visible a).short ℚ :=
  let k := P.labelMap Q m ρ hq hs a
  let hk := P.labelMap_compatible Q m ρ hq hs hm a
  (factor k hk).shortMap ℚ (factor_compatible k hk)

/-- 構成16.5 の `etaBlock` の零延長は命題16.2 の可視セル上の η そのもの。 -/
theorem three_map_etaBlock (a : Label D.value) :
    Three.map (P.etaBlock Q m ρ hq hm hs a) =
      eta (P.labelMap Q m ρ hq hs a) (P.labelMap_compatible Q m ρ hq hs hm a) := rfl

/-- 構成16.5 の `epsBlock` の零延長は命題16.2 の可視セル上の ε そのもの。 -/
theorem three_map_epsBlock (a : Label D.value) :
    Three.map (P.epsBlock Q m ρ hq hm hs a) =
      eps (P.labelMap Q m ρ hq hs a) (P.labelMap_compatible Q m ρ hq hs hm a) := rfl

/-- 構成16.5 の短複体での分解。命題16.2 の可視セル対応を二つの射から復元する。 -/
theorem component_eq_etaBlock_comp_epsBlock (a : Label D.value) :
    P.component Q ℚ m ρ hq hm hs a =
      P.etaBlock Q m ρ hq hm hs a ≫ P.epsBlock Q m ρ hq hm hs a := by
  rw [component_eq, etaBlock, epsBlock, ← CellMap.shortMap_thenMap]
  exact shortMap_congr ℚ (factor_project _ _).symm

/-- §16.3 末尾の全ラベルの分解。命題16.2 の粗視化・辺面整合・支持整合から
定義16.1 の診断複体上で直接比較との等式を得る。 -/
theorem comparison_decompose :
    P.comparison Q ℚ m ρ hq hm hs =
      Family.map (P.etaBlock Q m ρ hq hm hs) ≫ Family.map (P.epsBlock Q m ρ hq hm hs) := by
  rw [comparison_eq, ← Family.map_comp]
  exact congrArg Family.map (funext (P.component_eq_etaBlock_comp_epsBlock Q m ρ hq hm hs))

/-- 構成16.5 の各次数単射を全ラベルへ移す。命題16.2 の各可視セルでの単射は
`component_decompose` から得る。 -/
theorem epsBlock_map_injective (n : ℤ) :
    Function.Injective ((Family.map (P.epsBlock Q m ρ hq hm hs)).f n) :=
  Family.map_f_injective _ (fun a => (P.component_decompose Q m ρ hq hm hs a).2) n

/-- §16.3 末尾の頂点での有限直和表示。命題16.2 の直接比較に構成16.5 を適用し、
ラベルの有限性を定義16.1 の入力から得る。 -/
theorem comparison_sum_zero (x : ⨁ a, ((Q.visible a).V → ℚ)) :
    letI := P.finite_labels
    (P.comparison Q ℚ m ρ hq hm hs).f 0 (Family.sumEquiv0 Q.visible ℚ x) =
      Family.sumEquiv0 P.visible ℚ
        (DirectSum.lmap (fun a => (P.epsBlock Q m ρ hq hm hs a).τ₁.hom)
          (DirectSum.lmap (fun a => (P.etaBlock Q m ρ hq hm hs a).τ₁.hom) x)) := by
  letI := P.finite_labels
  rw [comparison_decompose]
  exact (congrArg ((Family.map (P.epsBlock Q m ρ hq hm hs)).f 0)
    (Family.map_sum_zero (P.etaBlock Q m ρ hq hm hs) x)).trans
    (Family.map_sum_zero (P.epsBlock Q m ρ hq hm hs) _)

/-- §16.3 末尾の辺での有限直和表示。命題16.2 の直接比較に構成16.5 を適用し、
ラベルの有限性を定義16.1 の入力から得る。 -/
theorem comparison_sum_one (x : ⨁ a, ((Q.visible a).E → ℚ)) :
    letI := P.finite_labels
    (P.comparison Q ℚ m ρ hq hm hs).f 1 (Family.sumEquiv1 Q.visible ℚ x) =
      Family.sumEquiv1 P.visible ℚ
        (DirectSum.lmap (fun a => (P.epsBlock Q m ρ hq hm hs a).τ₂.hom)
          (DirectSum.lmap (fun a => (P.etaBlock Q m ρ hq hm hs a).τ₂.hom) x)) := by
  letI := P.finite_labels
  rw [comparison_decompose]
  exact (congrArg ((Family.map (P.epsBlock Q m ρ hq hm hs)).f 1)
    (Family.map_sum_one (P.etaBlock Q m ρ hq hm hs) x)).trans
    (Family.map_sum_one (P.epsBlock Q m ρ hq hm hs) _)

/-- §16.3 末尾の面での有限直和表示。命題16.2 の直接比較に構成16.5 を適用し、
ラベルの有限性を定義16.1 の入力から得る。 -/
theorem comparison_sum_two (x : ⨁ a, ((Q.visible a).F → ℚ)) :
    letI := P.finite_labels
    (P.comparison Q ℚ m ρ hq hm hs).f 2 (Family.sumEquiv2 Q.visible ℚ x) =
      Family.sumEquiv2 P.visible ℚ
        (DirectSum.lmap (fun a => (P.epsBlock Q m ρ hq hm hs a).τ₃.hom)
          (DirectSum.lmap (fun a => (P.etaBlock Q m ρ hq hm hs a).τ₃.hom) x)) := by
  letI := P.finite_labels
  rw [comparison_decompose]
  exact (congrArg ((Family.map (P.epsBlock Q m ρ hq hm hs)).f 2)
    (Family.map_sum_two (P.etaBlock Q m ρ hq hm hs) x)).trans
    (Family.map_sum_two (P.epsBlock Q m ρ hq hm hs) _)

/-- §16.3 末尾の支持別の分解。命題16.2 の支持を粗側の集合とその逆像で制限し、
直接比較の分解と ε の各次数単射を同時に保つ。 -/
theorem comparison_restrict_decompose (B : Set U) :
    let P' := P.restrict (ρ ⁻¹' B)
    let Q' := Q.restrict B
    let ht := hs.restrict (Set.mapsTo_preimage ρ B)
    let e := Family.map (P'.epsBlock Q' m ρ hq hm ht)
    P'.comparison Q' ℚ m ρ hq hm ht = Family.map (P'.etaBlock Q' m ρ hq hm ht) ≫ e ∧
      ∀ n, Function.Injective (e.f n) :=
  ⟨comparison_decompose _ _ _ _ _ _ _, epsBlock_map_injective _ _ _ _ _ _ _⟩

/-- §16.3 の支持別の分解と命題16.2 の制限射との整合性。
粗側の任意の支持部分集合に対し、細側では同じ粗視化による逆像を使う。 -/
theorem comparison_restrictSupport_decompose (B : Set U) :
    let P' := P.restrict (ρ ⁻¹' B)
    let Q' := Q.restrict B
    let ht := hs.restrict (Set.mapsTo_preimage ρ B)
    P.comparison Q ℚ m ρ hq hm hs ≫ P.restrictSupport ℚ (ρ ⁻¹' B) =
      Q.restrictSupport ℚ B ≫ Family.map (P'.etaBlock Q' m ρ hq hm ht) ≫
        Family.map (P'.epsBlock Q' m ρ hq hm ht) := by
  rw [comparison_restrictSupport, comparison_decompose]

end Input
end SHIGURE.Diagnostic
