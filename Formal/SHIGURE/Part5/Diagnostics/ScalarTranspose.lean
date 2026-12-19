import Formal.SHIGURE.Part5.Diagnostics.PeriodComparison
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonLabels
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Data.Finite.Sigma

/-!
# 系16.16a　生成比較の双対の転置行列と可視セルの像

## Implementation notes

定理16.15 の双対チェイン写像に線形双対の転置公式を適用する。粗側と細側の
可視セル数は異なり得るので、基底の添字には別々の有限型を使う。具体的な基底は
ラベルと可視セルの依存対で添字付けし、番号への付け替えで出現の情報を失わずに
構成16.28 の整数係数でも同じ基底が使えるよう基底の係数を可換環とし、命題16.2 の `CellMap.atom` で転置行列の列を記述する。
-/

open Module Matrix
open scoped Classical
universe u v w y z r
noncomputable section
namespace SHIGURE.Diagnostic.Input

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {T : Type w} {U : Type y} {K M : Cells.{z}} (P : Input D K T) (Q : Input D M U)
  (Λ : Type r) [Field Λ] (m : CellMap K M) (ρ : T → U) (hq : Q.q = ρ ∘ P.q)
  (hm : m.Compatible) (hs : m.MapsSupport ρ P.support Q.support)

/-- 系16.16a の転置公式。命題16.2 の整合条件を満たす比較について、任意の整数次数と
両側の有限基底を取る。添字の等号判定は行列表示に使い、古典論理で与えられる。 -/
theorem toMatrix_dualComparison (n : ℤ) {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (b : Basis I Λ ((P.complex Λ).X n)) (c : Basis J Λ ((Q.complex Λ).X n)) :
    let F := P.comparison Q Λ m ρ hq hm hs
    LinearMap.toMatrix b.dualBasis c.dualBasis ((Period.dualChainMap F).f n).hom =
      (LinearMap.toMatrix c b (F.f n).hom)ᵀ :=
  LinearMap.toMatrix_transpose (B₁ := c) (B₂ := b) ((P.comparison Q Λ m ρ hq hm hs).f n).hom

section Basis

variable (R : Type r) [CommRing R] {I : Type*} (J : I → Type*) [Finite (Σ i, J i)]

/-- 構成16.28・系16.16a のラベル付きセル基底。添字の有限性は定義16.1 の有限ラベルと有限セル系から得る。 -/
def visibleBasis : Basis (Σ i, J i) R (∀ i, J i → R) :=
  Basis.ofEquivFun (LinearEquiv.piCurry R (fun i (_ : J i) => R)).symm

/-- 系16.16a の `visibleBasis` の座標。有限なラベル付きセルの各出現で値を読む。 -/
theorem visibleBasis_repr (x : ∀ i, J i → R) (i : I) (a : J i) :
    (visibleBasis R J).repr x ⟨i, a⟩ = x i a :=
  Basis.ofEquivFun_repr_apply _ _ _

/-- 系16.16a の `visibleBasis` の評価。有限なラベル付きセルの間で同じ出現だけが寄与する。 -/
theorem visibleBasis_apply (j : Σ i, J i) (i : I) (a : J i) :
    visibleBasis R J j i a = Finsupp.single ⟨i, a⟩ (1 : R) j := by
  rw [← visibleBasis_repr R J (visibleBasis R J j) i a, Basis.repr_self]
  simp only [Finsupp.single_apply, eq_comm]

/-- 系16.16a の辺・面共通の計算。命題16.2 の退化記号を含む像を自由チェインの係数へ移す。 -/
theorem visibleBasis_option (j : Σ i, J i) (i : I) (a : Option (J i)) :
    (a.map (visibleBasis R J j i)).getD 0 = CellMap.atom R (a.map (Sigma.mk i)) j := by
  cases a with
  | none => rfl
  | some b => exact visibleBasis_apply R J j i b

end Basis

/-- 系16.16a の転置行列の第 0 次成分。命題16.2 の頂点の像を同じラベルで記録する。 -/
theorem toMatrix_dualComparison_zero (a : Label D.value) (x : (P.visible a).V)
    (j : Σ b, (Q.visible b).V) :
    let _ := P.finite_labels
    let _ := Fintype.ofFinite (Σ b, (P.visible b).V)
    let _ := Fintype.ofFinite (Σ b, (Q.visible b).V)
    let b := visibleBasis Λ (fun i => (P.visible i).V)
    let c := visibleBasis Λ (fun i => (Q.visible i).V)
    let F := P.comparison Q Λ m ρ hq hm hs
    LinearMap.toMatrix b.dualBasis c.dualBasis ((Period.dualChainMap F).f 0).hom j ⟨a, x⟩ =
      Finsupp.single ⟨a, (P.labelMap Q m ρ hq hs a).v x⟩ (1 : Λ) j := by
  intro _ _ _ b c F
  erw [toMatrix_dualComparison P Q Λ m ρ hq hm hs 0 b c, Matrix.transpose_apply,
    LinearMap.toMatrix_apply, visibleBasis_repr, comparison_f_zero_apply]
  exact visibleBasis_apply Λ _ j a _

/-- 系16.16a の転置行列の第 1 次成分。命題16.2 の条件 1 で退化する辺の列は零となる。 -/
theorem toMatrix_dualComparison_one (a : Label D.value) (x : (P.visible a).E)
    (j : Σ b, (Q.visible b).E) :
    let _ := P.finite_labels
    let _ := Fintype.ofFinite (Σ b, (P.visible b).E)
    let _ := Fintype.ofFinite (Σ b, (Q.visible b).E)
    let b := visibleBasis Λ (fun i => (P.visible i).E)
    let c := visibleBasis Λ (fun i => (Q.visible i).E)
    let F := P.comparison Q Λ m ρ hq hm hs
    LinearMap.toMatrix b.dualBasis c.dualBasis ((Period.dualChainMap F).f 1).hom j ⟨a, x⟩ =
      CellMap.atom Λ (((P.labelMap Q m ρ hq hs a).e x).map (Sigma.mk a)) j := by
  intro _ _ _ b c F
  erw [toMatrix_dualComparison P Q Λ m ρ hq hm hs 1 b c, Matrix.transpose_apply,
    LinearMap.toMatrix_apply, visibleBasis_repr, comparison_f_one_apply]
  exact visibleBasis_option Λ _ j a _

/-- 系16.16a の転置行列の第 2 次成分。命題16.2 の条件 2 で退化する面の列は零となる。 -/
theorem toMatrix_dualComparison_two (a : Label D.value) (x : (P.visible a).F)
    (j : Σ b, (Q.visible b).F) :
    let _ := P.finite_labels
    let _ := Fintype.ofFinite (Σ b, (P.visible b).F)
    let _ := Fintype.ofFinite (Σ b, (Q.visible b).F)
    let b := visibleBasis Λ (fun i => (P.visible i).F)
    let c := visibleBasis Λ (fun i => (Q.visible i).F)
    let F := P.comparison Q Λ m ρ hq hm hs
    LinearMap.toMatrix b.dualBasis c.dualBasis ((Period.dualChainMap F).f 2).hom j ⟨a, x⟩ =
      CellMap.atom Λ (((P.labelMap Q m ρ hq hs a).f x).map (Sigma.mk a)) j := by
  intro _ _ _ b c F
  erw [toMatrix_dualComparison P Q Λ m ρ hq hm hs 2 b c, Matrix.transpose_apply,
    LinearMap.toMatrix_apply, visibleBasis_repr, comparison_f_two_apply]
  exact visibleBasis_option Λ _ j a _

/-- 系16.16a の転置行列の零列。命題16.2 の条件 1 の退化辺を元のセル対応で判定する。 -/
theorem toMatrix_dualComparison_one_of_none (a : Label D.value) (x : (P.visible a).E)
    (hx : m.e x.val = none) :
    let _ := P.finite_labels
    let _ := Fintype.ofFinite (Σ b, (P.visible b).E)
    let _ := Fintype.ofFinite (Σ b, (Q.visible b).E)
    let b := visibleBasis Λ (fun i => (P.visible i).E)
    let c := visibleBasis Λ (fun i => (Q.visible i).E)
    let F := P.comparison Q Λ m ρ hq hm hs
    ∀ j, LinearMap.toMatrix b.dualBasis c.dualBasis
      ((Period.dualChainMap F).f 1).hom j ⟨a, x⟩ = 0 := by
  intro _ _ _ b c F j
  refine (toMatrix_dualComparison_one P Q Λ m ρ hq hm hs a x j).trans ?_
  rw [labelMap_eq,
    (m.visibleMap_e_eq_none_iff P.mono Q.mono hs (P.maps_label Q ρ hq a) x).mpr hx]
  rfl

/-- 系16.16a の転置行列の零列。命題16.2 の条件 2 の退化面を元のセル対応で判定する。 -/
theorem toMatrix_dualComparison_two_of_none (a : Label D.value) (x : (P.visible a).F)
    (hx : m.f x.val = none) :
    let _ := P.finite_labels
    let _ := Fintype.ofFinite (Σ b, (P.visible b).F)
    let _ := Fintype.ofFinite (Σ b, (Q.visible b).F)
    let b := visibleBasis Λ (fun i => (P.visible i).F)
    let c := visibleBasis Λ (fun i => (Q.visible i).F)
    let F := P.comparison Q Λ m ρ hq hm hs
    ∀ j, LinearMap.toMatrix b.dualBasis c.dualBasis
      ((Period.dualChainMap F).f 2).hom j ⟨a, x⟩ = 0 := by
  intro _ _ _ b c F j
  refine (toMatrix_dualComparison_two P Q Λ m ρ hq hm hs a x j).trans ?_
  rw [labelMap_eq,
    (m.visibleMap_f_eq_none_iff P.mono Q.mono hs (P.maps_label Q ρ hq a) x).mpr hx]
  rfl

end SHIGURE.Diagnostic.Input
