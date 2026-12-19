import Formal.SHIGURE.Part5.Transport.ConstraintLedger
import Mathlib.Data.ZMod.Basic

/-!
# 構成14.10c　公開量を固定した台帳の評価と条件付き解

## Implementation notes

例8.7の六係数候補から公開量が (1,1) の部分を切り出す。初めから係数の組を
二変数に限ると候補の網羅性が見えないため、更新と圧縮の各第二成分を許容性から復元する。
その上で評価条件を部分集合として課す。評価条件を満たす部分型から、
輸送後の意味側の台帳と実際の apply への制約を読み取る。
-/

open SHIGURE.SemanticChanges.CompletionCandidates

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Ledger
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- 例8.7の基底と公開量を固定したすべての係数候補。 -/
abbrev Fixed (R : Type u) [CommRing R] :=
  {x : LedgerCoefficients R // x.val 0 = 1 ∧ x.val 1 = 1}

/-- 例8.7の分割方向と圧縮方向を指定して固定公開量の候補を作る。 -/
def split (lam mu : R) : Fixed R :=
  ⟨ledgerSplitCoefficients lam mu, rfl, rfl⟩

/-- 構成14.10c の評価は更新と圧縮の各第一成分を読む。 -/
def evaluation (x : Fixed R) : R × R := (x.val.val 2, x.val.val 4)

/-- 例8.7の候補の評価は元のパラメータを回復する。 -/
theorem evaluation_split (lam mu : R) : evaluation (split lam mu) = (lam, mu) := rfl

/-- 例8.7の固定公開量の候補はすべて二変数の表示を持つ。 -/
theorem split_evaluation (x : Fixed R) :
    split (evaluation x).1 (evaluation x).2 = x := by
  have hi := x.val.property.1
  have hj := x.val.property.2
  rw [x.property.1, x.property.2, one_mul, one_mul] at hi hj
  have hd : x.val.val 3 = 1 - x.val.val 2 := eq_sub_iff_add_eq'.mpr hi
  have hs : x.val.val 5 = -x.val.val 4 := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hj)
  apply Subtype.ext
  apply Subtype.ext
  funext k
  fin_cases k
  · exact x.property.1.symm
  · exact x.property.2.symm
  · rfl
  · exact hd.symm
  · rfl
  · exact hs.symm

/-- 固定した基底で、構成14.10c の評価は候補と二変数の間の全単射になる。 -/
def evaluationEquiv (R : Type u) [CommRing R] : Fixed R ≃ R × R where
  toFun := evaluation
  invFun e := split e.1 e.2
  left_inv := split_evaluation
  right_inv e := evaluation_split e.1 e.2

/-- 任意の環射は二つの単位係数を保つので、固定した公開量の候補を運ぶ。 -/
def mapFixed (β : R →+* S) (x : Fixed R) : Fixed S :=
  ⟨mapCoefficients β x.val, by
    simp only [mapCoefficients_apply, x.property.1, x.property.2, map_one, and_self]⟩

/-- 構成14.10c の評価は二つの座標への環射の作用と可換する。 -/
theorem evaluation_mapFixed (β : R →+* S) (x : Fixed R) :
    evaluation (mapFixed β x) = (β (evaluation x).1, β (evaluation x).2) := rfl

/-- 例8.7の六係数の輸送を二変数の表示で計算する。 -/
theorem mapFixed_split (β : R →+* S) (lam mu : R) :
    mapFixed β (split lam mu) = split (β lam) (β mu) :=
  (split_evaluation (mapFixed β (split lam mu))).symm

/-- 構成14.10c のパラメータ表示は例8.7の意味側の三つの線形写像すべてを運ぶ。 -/
theorem mapSemantic_split (β : R →+* S) (lam mu : R) :
    mapSemantic β (ledgerSplitData lam mu) = ledgerSplitData (β lam) (β mu) := by
  rw [ledgerSplitData, mapSemantic_ledgerLinearEquiv]
  exact congrArg (fun x : Fixed S => ledgerLinearEquiv x.val) (mapFixed_split β lam mu)

/-- 構成14.10c の部分集合は第一成分だけを零に固定する。 -/
def V (R : Type u) [CommRing R] : Set (R × R) := {e | e.1 = 0}

/-- 構成14.10c の評価条件を例8.7の分割係数で直接判定する。 -/
theorem evaluation_split_mem_V_iff (lam mu : R) :
    evaluation (split lam mu) ∈ V R ↔ lam = 0 := Iff.rfl

/-- 構成14.10c の評価条件は、実際の apply が第一成分を変えないことと同値。 -/
theorem evaluation_mem_V_iff_apply (x : Fixed R) :
    evaluation x ∈ V R ↔ ∀ (v : Fin 2 → R) (a : R),
      (ledgerLinearEquiv x.val).val.step R .apply v a 0 = v 0 := by
  have first (v : Fin 2 → R) (a : R) :
      (ledgerLinearEquiv x.val).val.step R .apply v a 0 = v 0 + (evaluation x).1 * a := by
    change (v + fun k : Fin 2 =>
      (ledgerRawOfCoefficients x.val.val).i.app R (fun _ => a) ⟨k⟩) 0 = _
    rw [ledger_i_app]
    rfl
  change (evaluation x).1 = 0 ↔ _
  constructor
  · intro h v a
    rw [first, h, zero_mul, add_zero]
  · intro h
    have h₁ := h 0 1
    rw [first, mul_one] at h₁
    exact add_left_cancel (h₁.trans (add_zero _).symm)

/-- 構成14.10c。任意の環射は評価の部分集合を保つ。 -/
theorem map_mem_V (β : R →+* S) {e : R × R} (h : e ∈ V R) :
    (β e.1, β e.2) ∈ V S :=
  (congrArg β (show e.1 = 0 from h)).trans (map_zero β)

/-- 構成14.10c の基底と公開量を固定した条件付き解の全体。 -/
abbrev Conditional (R : Type u) [CommRing R] := {x : Fixed R // evaluation x ∈ V R}

/-- 構成14.10c。評価条件の保存により、任意の環射で全条件付き解を運ぶ。 -/
def mapConditional (β : R →+* S) (x : Conditional R) : Conditional S :=
  ⟨mapFixed β x.val, map_mem_V β x.property⟩

/-- 構成14.10c で運ばれた解の評価は自由な圧縮係数を保持する。 -/
theorem evaluation_mapConditional (β : R →+* S) (x : Conditional R) :
    evaluation (mapConditional β x).val = (0, β (evaluation x.val).2) := by
  change evaluation (mapFixed β x.val) = _
  rw [evaluation_mapFixed, show (evaluation x.val).1 = 0 from x.property, map_zero]

/-- 例8.7の意味側で、運ばれた解は更新方向が第二成分だけの台帳になる。 -/
theorem mapConditional_data (β : R →+* S) (x : Conditional R) :
    ledgerLinearEquiv (mapConditional β x).val.val =
      ledgerSplitData 0 (β (evaluation x.val).2) := by
  have h := split_evaluation (mapConditional β x).val
  rw [evaluation_mapConditional] at h
  exact congrArg (fun y : Fixed S => ledgerLinearEquiv y.val) h.symm

/-- 構成14.10c の恒等環射による条件付き解の輸送。 -/
theorem mapConditional_id (x : Conditional R) : mapConditional (RingHom.id R) x = x := rfl

/-- 構成14.10c の合成環射による条件付き解の輸送。 -/
theorem mapConditional_comp (β : R →+* S) (γ : S →+* T) (x : Conditional R) :
    mapConditional (γ.comp β) x = mapConditional γ (mapConditional β x) := rfl

/-- 構成14.10c の保存の例。整数上の圧縮係数 3 の解を標数 2 で実際に評価する。 -/
theorem modTwo_preserves :
    evaluation (mapConditional (Int.castRingHom (ZMod 2))
      ⟨split (0 : ℤ) 3, rfl⟩).val = (0, 1) := by
  rw [evaluation_mapConditional]
  exact Prod.ext rfl (show Int.castRingHom (ZMod 2) (3 : ℤ) = 1 by decide)

/-- 構成14.10c の反映の失敗。更新係数 2 は整数上で非零だが標数 2 で消える。 -/
theorem modTwo_not_reflects :
    evaluation (split (2 : ℤ) 3) ∉ V ℤ ∧
      evaluation (mapFixed (Int.castRingHom (ZMod 2)) (split (2 : ℤ) 3)) ∈ V (ZMod 2) := by
  rw [mapFixed_split, evaluation_split_mem_V_iff, evaluation_split_mem_V_iff]
  decide

end SHIGURE.Transport.Constraint.Ledger
