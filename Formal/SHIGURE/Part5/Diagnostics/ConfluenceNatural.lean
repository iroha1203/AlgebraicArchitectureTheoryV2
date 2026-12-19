import Formal.SHIGURE.Part5.Diagnostics.ConfluenceCoordinates

/-!
# 命題16.10　交差の交代微分とセルの微分の可換性

## Implementation notes

端点差と三辺の交代和を、同じ交差の添字を保つ `descend` に沿う引き戻しに分ける。
符号を各セル次数で展開する代わりに、一つの引き戻しに対して `delta_restrict` を使う。
これにより頂点、辺、面の交代微分が定義16.1 の一つの短複体の射になる。
-/

open CategoryTheory
universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Confluence

variable {ι : Type u} [Fintype ι] {T : Type*} {K : Cells.{v}}
  (U : Support K T) (h : U.FaceMono) (A : ι → Set T) (n : ℕ) (Λ : Type r) [CommRing Λ]

/-- 命題16.10 の `alternating` の自然性。支持の包含 e は定義16.1 の各面への
制限で `FaceMono` が与え、各セルで同じ交差を選ぶ `restrict` が使える。 -/
theorem alternating_descend [LinearOrder ι] {X Y : Type*} {p : X → Set T} {q : Y → Set T}
    (f : X → Y) (e : ∀ x, p x ⊆ q (f x)) (z : Occurrence q A n → Λ) :
    alternating A n p Λ (z ∘ descend A n f e) =
      alternating A n q Λ z ∘ descend A (n+1) f e := by
  funext ⟨x, S⟩
  exact congrFun (delta_restrict n (blocks_mono A (e x)) (fun i => z ⟨f x, i⟩)) S

/-- 命題16.10 の交差セル系における `d0` の関数表示。定義16.1 の支持の単調性から
辺の両端で同じ添字の交差に制限する。 -/
theorem intersections_d0 (z : Occurrence U.v A n → Λ) :
    (intersections U h A n).d0 Λ z =
      z ∘ descend A n K.t h.tgt - z ∘ descend A n K.s h.src :=
  funext ((intersections U h A n).d0_apply Λ z)

/-- 命題16.10 の交差セル系における `d1` の関数表示。定義16.1 の支持の単調性から
面の三辺で同じ添字の交差に制限する。 -/
theorem intersections_d1 (z : Occurrence U.e A n → Λ) :
    (intersections U h A n).d1 Λ z =
      z ∘ descend A n K.e01 h.first - z ∘ descend A n K.e02 h.middle +
        z ∘ descend A n K.e12 h.last :=
  funext ((intersections U h A n).d1_apply Λ z)

variable [LinearOrder ι]

/-- 命題16.10 の交代微分と端点差の可換性。定義16.1 の支持の単調性を両端で使う。 -/
theorem d0_alternating (z : Occurrence U.v A n → Λ) :
    (intersections U h A (n+1)).d0 Λ (alternating A n U.v Λ z) =
      alternating A n U.e Λ ((intersections U h A n).d0 Λ z) := by
  rw [intersections_d0, intersections_d0, map_sub, alternating_descend, alternating_descend]

/-- 命題16.10 の交代微分と三辺の交代和の可換性。定義16.1 の支持の単調性を
三辺の各出現に適用する。 -/
theorem d1_alternating (z : Occurrence U.e A n → Λ) :
    (intersections U h A (n+1)).d1 Λ (alternating A n U.e Λ z) =
      alternating A n U.f Λ ((intersections U h A n).d1 Λ z) := by
  rw [intersections_d1, intersections_d1, map_add, map_sub,
    alternating_descend, alternating_descend, alternating_descend]

/-- 命題16.10 の有限 Mayer–Vietoris 複体の交代微分。定義16.1 の支持の単調性と
係数環のもとで、各交差の診断コチェインの短複体を結ぶ。 -/
def alternatingMap :
    (intersections U h A n).short Λ ⟶ (intersections U h A (n+1)).short Λ where
  τ₁ := ModuleCat.ofHom (alternating A n U.v Λ)
  τ₂ := ModuleCat.ofHom (alternating A n U.e Λ)
  τ₃ := ModuleCat.ofHom (alternating A n U.f Λ)
  comm₁₂ := ModuleCat.hom_ext (LinearMap.ext (d0_alternating U h A n Λ))
  comm₂₃ := ModuleCat.hom_ext (LinearMap.ext (d1_alternating U h A n Λ))

end SHIGURE.Diagnostic.Confluence
