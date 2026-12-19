import Formal.SHIGURE.Part5.Diagnostics.ScalarTranspose

/-!
# 構成16.28　可視セルの整数比較行列

## Implementation notes

命題16.2 の比較を粗側の可視基底で評価し、細側の可視基底で座標を読む。
行と列に定義16.1 のラベルとセルの対を残すことで、同じセルを異なるラベルで
読む場合を区別できる。辺と面では像を `some j` と照合する。退化記号は
どの列とも一致しないため、退化セルの行はすべて零になる。
添字の有限性は `Input.finite_labels` と各可視セル系の有限性から従う。
-/

open scoped Classical
universe u v w y z
noncomputable section
namespace SHIGURE.Diagnostic.Input

/-- 構成16.28 の辺と面に共通の計算。命題16.2 の退化規約を整数係数で評価する。
等号判定は可視基底の列添字のものを使う。 -/
private theorem atom_int_apply {I : Type*} [DecidableEq I] (i : Option I) (j : I) :
    CellMap.atom ℤ i j = if i = some j then 1 else 0 := by
  cases i <;> simp only [CellMap.atom_none, Finsupp.zero_apply, reduceCtorEq,
    ↓reduceIte, CellMap.atom_some, Finsupp.single_apply, Option.some.injEq]

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {T : Type w} {U : Type y} {K M : Cells.{z}} (P : Input D K T) (Q : Input D M U)
  (m : CellMap K M) (ρ : T → U) (hq : Q.q = ρ ∘ P.q)
  (hm : m.Compatible) (hs : m.MapsSupport ρ P.support Q.support)

/-- 構成16.28 の零次比較行列。命題16.2 の粗視化と支持整合により、細頂点の像は
同じラベルで可視であり、その列だけが 1 になる。 -/
theorem toMatrix_integerComparison_zero (a : Label D.value) (x : (P.visible a).V)
    (j : Σ b, (Q.visible b).V) :
    let _ := P.finite_labels
    let _ := Fintype.ofFinite (Σ b, (P.visible b).V)
    let _ := Fintype.ofFinite (Σ b, (Q.visible b).V)
    let b := visibleBasis ℤ (fun i => (P.visible i).V)
    let c := visibleBasis ℤ (fun i => (Q.visible i).V)
    let F := P.comparison Q ℤ m ρ hq hm hs
    LinearMap.toMatrix c b (F.f 0).hom ⟨a, x⟩ j =
      if Sigma.mk a ((P.labelMap Q m ρ hq hs a).v x) = j then 1 else 0 := by
  intro _ _ _ b c F
  erw [LinearMap.toMatrix_apply, visibleBasis_repr, comparison_f_zero_apply]
  exact (visibleBasis_apply ℤ _ j a _).trans Finsupp.single_apply

/-- 構成16.28 の一次比較行列。命題16.2 の条件 1–3 の下で、細辺の行を
ラベル付きの粗辺の像から決める。退化辺では全列の成分が 0 となる。 -/
theorem toMatrix_integerComparison_one (a : Label D.value) (x : (P.visible a).E)
    (j : Σ b, (Q.visible b).E) :
    let _ := P.finite_labels
    let _ := Fintype.ofFinite (Σ b, (P.visible b).E)
    let _ := Fintype.ofFinite (Σ b, (Q.visible b).E)
    let b := visibleBasis ℤ (fun i => (P.visible i).E)
    let c := visibleBasis ℤ (fun i => (Q.visible i).E)
    let F := P.comparison Q ℤ m ρ hq hm hs
    LinearMap.toMatrix c b (F.f 1).hom ⟨a, x⟩ j =
      if ((P.labelMap Q m ρ hq hs a).e x).map (Sigma.mk a) = some j then 1 else 0 := by
  intro _ _ _ b c F
  erw [LinearMap.toMatrix_apply, visibleBasis_repr, comparison_f_one_apply]
  exact (visibleBasis_option ℤ _ j a _).trans (atom_int_apply _ j)

/-- 構成16.28 の二次比較行列。命題16.2 の条件 1–3 の下で、細面の行を
ラベル付きの粗面の像から決める。退化面では全列の成分が 0 となる。 -/
theorem toMatrix_integerComparison_two (a : Label D.value) (x : (P.visible a).F)
    (j : Σ b, (Q.visible b).F) :
    let _ := P.finite_labels
    let _ := Fintype.ofFinite (Σ b, (P.visible b).F)
    let _ := Fintype.ofFinite (Σ b, (Q.visible b).F)
    let b := visibleBasis ℤ (fun i => (P.visible i).F)
    let c := visibleBasis ℤ (fun i => (Q.visible i).F)
    let F := P.comparison Q ℤ m ρ hq hm hs
    LinearMap.toMatrix c b (F.f 2).hom ⟨a, x⟩ j =
      if ((P.labelMap Q m ρ hq hs a).f x).map (Sigma.mk a) = some j then 1 else 0 := by
  intro _ _ _ b c F
  erw [LinearMap.toMatrix_apply, visibleBasis_repr, comparison_f_two_apply]
  exact (visibleBasis_option ℤ _ j a _).trans (atom_int_apply _ j)

end SHIGURE.Diagnostic.Input
