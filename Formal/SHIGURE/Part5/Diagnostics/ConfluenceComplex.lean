import Formal.SHIGURE.Part5.Diagnostics.ConfluenceContract
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceRestriction

/-!
# 命題16.10　各セルで完全な有限 Mayer–Vietoris 複体

## Implementation notes

横方向の次数を交差に使うブロック数とし、和集合の項を次数 0 に置く。
自然数次数の `CochainComplex` を使うと、セルごとに違う長さの列を同じ次数で
比較できる。長さは可視ブロック数を超えた項が零対象であることから分かる。
見えるブロックがないセルでは全次数の添字が空なので、縮約頂点の選択は不要である。
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace SHIGURE.Diagnostic.Confluence

variable {ι : Type*} [LinearOrder ι] (C : Finset ι) (Λ : Type*) [CommRing Λ]

/-- 命題16.10 の一セルの増大写像は単射。次数 0 の添字があれば
そこから可視ブロックの非空性を得て `contract_delta_zero` を適用する。 -/
theorem delta_zero_injective : Function.Injective (delta C 0 Λ) := by
  intro z w h
  funext S
  have hc := S.property.2.2
  rw [← contract_delta_zero hc z, h, contract_delta_zero hc w]

/-- 命題16.10 の一セルの正次数での完全性。定義16.1 の任意の係数環上で
可視ブロックがあるときは縮約で、ないときは零関数で原像を与える。 -/
theorem delta_exact (n : ℕ) : Function.Exact (delta C n Λ) (delta C (n+1) Λ) := by
  intro z
  constructor
  · intro hz
    by_cases hc : C.Nonempty
    · refine ⟨contract C n Λ (C.max' hc) z, ?_⟩
      have e := delta_contract_add_contract_delta hc z
      rwa [hz, map_zero, add_zero] at e
    · exact ⟨0, funext fun S => (hc S.property.2.2).elim⟩
  · rintro ⟨w, rfl⟩
    exact delta_delta n w

/-- 命題16.10 の有限交代複体。定義16.1 の係数環とセルを含むブロックの
有限集合 C を使い、任意の全順序に沿って交代符号を付ける。 -/
def rowComplex : CochainComplex (ModuleCat Λ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of Λ (Row C n Λ))
    (fun n => ModuleCat.ofHom (delta C n Λ))
    (fun n => ModuleCat.hom_ext (LinearMap.ext (delta_delta n)))

/-- 命題16.10 の `rowComplex` の第 n 項は、各セル上の n 重交差の関数加群。 -/
theorem rowComplex_X (n : ℕ) :
    (rowComplex C Λ).X n = ModuleCat.of Λ (Row C n Λ) := rfl

/-- 命題16.10 の `rowComplex` の微分は有限交差からの交代制限。 -/
theorem rowComplex_d (n : ℕ) :
    (rowComplex C Λ).d n (n+1) = ModuleCat.ofHom (delta C n Λ) :=
  CochainComplex.of_d _ _ _ n

/-- 命題16.10 の主張のうち各セル上の完全性。増大を含むすべての次数で
定義16.1 の任意の係数環について成立する。 -/
theorem rowComplex_exactAt (n : ℕ) : (rowComplex C Λ).ExactAt n := by
  cases n with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' _ 0 0 1 (by simp) (by simp)]
    apply (ShortComplex.exact_iff_mono _ ((rowComplex C Λ).shape 0 0 (by simp))).mpr
    change Mono ((rowComplex C Λ).d 0 1)
    rw [rowComplex_d, ModuleCat.mono_iff_injective]
    exact delta_zero_injective C Λ
  | succ n =>
    rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact ((rowComplex C Λ).d n (n+1)) ((rowComplex C Λ).d (n+1) (n+2))
    rw [rowComplex_d, rowComplex_d C Λ (n+1)]
    exact delta_exact C Λ n

/-- 命題16.10 の有限性。交差に使う個数がセルの可視ブロック数を超えると
その次数には添字がなく、関数加群は零対象になる。 -/
theorem rowComplex_isZero {n : ℕ} (hn : C.card < n) : IsZero ((rowComplex C Λ).X n) := by
  rw [rowComplex_X, ModuleCat.isZero_iff_subsingleton]
  haveI : IsEmpty (Index C n) :=
    ⟨fun S => hn.not_ge (S.property.2.1 ▸ Finset.card_le_card S.property.1)⟩
  exact inferInstanceAs (Subsingleton (Row C n Λ))

end SHIGURE.Diagnostic.Confluence
