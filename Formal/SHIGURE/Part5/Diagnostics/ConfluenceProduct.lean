import Formal.SHIGURE.Part5.Diagnostics.ConfluenceComplex

/-!
# 命題16.10　固定したセル次数での有限 Mayer–Vietoris 複体

## Implementation notes

同じ次数のセルを型 `I` にまとめ、セルごとの関数加群の直積を取る。
交差を先に固定してセルを選び直す表示に比べ、各セルの縮約から得た原像を
そのまま並べられる。交差の次数の上限には合流する値の個数だけを使う。
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace SHIGURE.Diagnostic.Confluence

variable {I ι : Type*}

/-- 命題16.10 の n 重交差の座標。定義16.1 の頂点、辺、面のいずれかを I に取り、
各セル x が見えるブロック集合 C x に応じて座標を並べる。 -/
abbrev Sections (C : I → Finset ι) (n : ℕ) (Λ : Type*) := ∀ x, Row (C x) n Λ

variable [LinearOrder ι] (C : I → Finset ι)

section Horizontal

variable (n : ℕ) (Λ : Type*) [CommRing Λ]

/-- 命題16.10 の横方向の微分。定義16.1 の係数環上で任意の添字順序を選び、
セルへの射影後に交代制限を施す。 -/
def horizontal : Sections C n Λ →ₗ[Λ] Sections C (n+1) Λ :=
  LinearMap.pi fun x => (delta (C x) n Λ).comp (LinearMap.proj x)

/-- 命題16.10 の `horizontal` は各セル x 上でその可視ブロックの交代微分となる。 -/
theorem horizontal_apply (z : Sections C n Λ) (x : I) :
    horizontal C n Λ z x = delta (C x) n Λ (z x) := rfl

/-- 命題16.10 の横方向の二乗零。定義16.1 の係数環でセルごとに `delta_delta` を使う。 -/
theorem horizontal_horizontal (z : Sections C n Λ) :
    horizontal C (n+1) Λ (horizontal C n Λ z) = 0 :=
  funext fun x => delta_delta n (z x)

end Horizontal

variable (Λ : Type*) [CommRing Λ] (n : ℕ)

/-- 命題16.10 の増大写像の単射性。和集合の座標は各セルでの増大写像から復元できる。 -/
theorem horizontal_zero_injective : Function.Injective (horizontal C 0 Λ) :=
  fun _ _ h => funext fun x => delta_zero_injective (C x) Λ (congrFun h x)

/-- 命題16.10 の正の交差次数での完全性。定義16.1 の係数環上で
各セルの `delta_exact` が与える原像を集める。 -/
theorem horizontal_exact : Function.Exact (horizontal C n Λ) (horizontal C (n+1) Λ) := by
  intro z
  constructor
  · intro hz
    have h (x : I) := (delta_exact (C x) Λ n (z x)).mp (congrFun hz x)
    choose w hw using h
    exact ⟨w, funext hw⟩
  · rintro ⟨w, rfl⟩
    exact horizontal_horizontal C n Λ w

/-- 命題16.10 の横方向の複体。定義16.1 の係数環上で、各セルの可視ブロックから
全交差の列を作り、和集合を次数 0 に置く。 -/
def sectionsComplex : CochainComplex (ModuleCat Λ) ℕ :=
  CochainComplex.of (fun k => ModuleCat.of Λ (Sections C k Λ))
    (fun k => ModuleCat.ofHom (horizontal C k Λ))
    (fun k => ModuleCat.hom_ext (LinearMap.ext (horizontal_horizontal C k Λ)))

/-- 命題16.10 の `sectionsComplex` の次数 n の項は各セルの関数加群の直積。 -/
theorem sectionsComplex_X :
    (sectionsComplex C Λ).X n = ModuleCat.of Λ (Sections C n Λ) := rfl

/-- 命題16.10 の `sectionsComplex` の隣接微分はセルごとの交代制限。 -/
theorem sectionsComplex_d :
    (sectionsComplex C Λ).d n (n+1) = ModuleCat.ofHom (horizontal C n Λ) :=
  CochainComplex.of_d _ _ _ n

/-- 命題16.10 の横方向の完全性。定義16.1 の任意の係数環で、
増大の単射性と正次数の完全性を `sectionsComplex` の全次数に移す。 -/
theorem sectionsComplex_exactAt : (sectionsComplex C Λ).ExactAt n := by
  cases n with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' _ 0 0 1 (by simp) (by simp)]
    apply (ShortComplex.exact_iff_mono _ ((sectionsComplex C Λ).shape 0 0 (by simp))).mpr
    change Mono ((sectionsComplex C Λ).d 0 1)
    rw [sectionsComplex_d, ModuleCat.mono_iff_injective]
    exact horizontal_zero_injective C Λ
  | succ n =>
    rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact ((sectionsComplex C Λ).d n (n+1)) ((sectionsComplex C Λ).d (n+1) (n+2))
    rw [sectionsComplex_d, sectionsComplex_d C Λ (n+1)]
    exact horizontal_exact C Λ n

/-- 命題16.10 の合流する値の有限性から得る一様な上限。交差次数が値の総数を
超えれば、どのセルにも座標が残らず、横方向の複体の項は零対象になる。 -/
theorem sectionsComplex_isZero [Fintype ι] {k : ℕ} (hk : Fintype.card ι < k) :
    IsZero ((sectionsComplex C Λ).X k) := by
  rw [sectionsComplex_X, ModuleCat.isZero_iff_subsingleton]
  haveI (x : I) : Subsingleton (Row (C x) k Λ) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (rowComplex_isZero (C x) Λ (lt_of_le_of_lt (Finset.card_le_univ _) hk))
  exact inferInstanceAs (Subsingleton (Sections C k Λ))

end SHIGURE.Diagnostic.Confluence
