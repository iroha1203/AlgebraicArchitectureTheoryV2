import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerCandidateExamples

/-!
# 構成14.10c　例8.7の六係数と意味側の台帳の輸送

## Implementation notes

許容性を課す前の係数で二つの残差を計算する。例8.7の `ledgerLinearEquiv` で
任意の意味側の台帳から六係数を取り出せるので、固定した公開量を仮定せずに
三つの自然な線形写像を運べる。係数の等式に加え、実際の観測と二つの操作の
可換性を示し、係数表示を介した輸送が状態と入力への成分ごとの作用に対応することを確認する。
-/

open SHIGURE.SemanticChanges SHIGURE.SemanticChanges.CompletionCandidates

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Ledger
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- 構成14.10c で検査する apply と compact の残差。例8.7の係数順を使う。 -/
def residuals (x : Fin 6 → R) : R × R :=
  (x 0 * x 2 + x 1 * x 3 - 1, x 0 * x 4 + x 1 * x 5)

/-- 例8.7の自然な線形写像に対する許容性を二つの残差で判定する。 -/
theorem admissible_iff_residuals_eq_zero (x : Fin 6 → R) :
    (ledgerRawOfCoefficients x).Admissible ↔ residuals x = (0, 0) := by
  rw [ledger_admissible_iff]
  simp only [residuals, Prod.mk.injEq, sub_eq_zero]

/-- 構成14.10c。任意の環射は、許容性の成否によらず両残差と可換する。 -/
theorem residuals_map (β : R →+* S) (x : Fin 6 → R) :
    residuals (β ∘ x) = (β (residuals x).1, β (residuals x).2) := by
  simp only [residuals, Function.comp_apply, map_sub, map_one, map_add, map_mul]

/-- 構成14.10c。両残差の消滅を使い、例8.7の全係数候補を運ぶ。 -/
def mapCoefficients (β : R →+* S) (x : LedgerCoefficients R) : LedgerCoefficients S :=
  ⟨β ∘ x.val, by
    apply (ledger_admissible_iff _).mp
    apply (admissible_iff_residuals_eq_zero _).mpr
    have h := (admissible_iff_residuals_eq_zero x.val).mp
      ((ledger_admissible_iff x.val).mpr x.property)
    rw [residuals_map, h]
    exact Prod.ext (map_zero β) (map_zero β)⟩

/-- 各成分は同じ環射の像であり、p, i, j のどの成分も落とさない。 -/
theorem mapCoefficients_apply (β : R →+* S) (x : LedgerCoefficients R) (k : Fin 6) :
    (mapCoefficients β x).val k = β (x.val k) := rfl

/-- 構成14.10c の恒等環射は例8.7の全係数を固定する。 -/
theorem mapCoefficients_id (x : LedgerCoefficients R) :
    mapCoefficients (RingHom.id R) x = x := rfl

/-- 構成14.10c の合成環射は例8.7の全係数を順に運ぶ。 -/
theorem mapCoefficients_comp (β : R →+* S) (γ : S →+* T) (x : LedgerCoefficients R) :
    mapCoefficients (γ.comp β) x = mapCoefficients γ (mapCoefficients β x) := rfl

/-- 例8.7の行列抽出と再構成により、全代数上の自然な線形写像の組を運ぶ。 -/
def mapSemantic (β : R →+* S) (D : LedgerLinearData R) : LedgerLinearData S :=
  ledgerLinearEquiv (mapCoefficients β (ledgerLinearEquiv.symm D))

/-- 構成14.10c の六係数の輸送と意味側の輸送は例8.7の同値を通して一致する。 -/
theorem mapSemantic_ledgerLinearEquiv (β : R →+* S) (x : LedgerCoefficients R) :
    mapSemantic β (ledgerLinearEquiv x) = ledgerLinearEquiv (mapCoefficients β x) := by
  rw [mapSemantic, Equiv.symm_apply_apply]

/-- 例8.7の意味側でも恒等環射は三つの線形写像を固定する。 -/
theorem mapSemantic_id (D : LedgerLinearData R) :
    mapSemantic (RingHom.id R) D = D := by
  rw [mapSemantic, mapCoefficients_id, Equiv.apply_symm_apply]

/-- 例8.7の意味側でも二つの環射による輸送は合成環射による輸送に一致する。 -/
theorem mapSemantic_comp (β : R →+* S) (γ : S →+* T) (D : LedgerLinearData R) :
    mapSemantic (γ.comp β) D = mapSemantic γ (mapSemantic β D) := by
  obtain ⟨x, rfl⟩ := ledgerLinearEquiv.surjective D
  rw [mapSemantic_ledgerLinearEquiv, mapSemantic_ledgerLinearEquiv,
    mapSemantic_ledgerLinearEquiv, mapCoefficients_comp]

/-- 構成14.10c。任意の意味側の台帳で状態の成分輸送と read が可換する。 -/
theorem mapSemantic_read (β : R →+* S) (D : LedgerLinearData R) (v : Fin 2 → R) :
    (mapSemantic β D).val.read S (β ∘ v) = β (D.val.read R v) := by
  obtain ⟨x, rfl⟩ := ledgerLinearEquiv.surjective D
  rw [mapSemantic_ledgerLinearEquiv]
  change (ledgerRawOfCoefficients (β ∘ x.val)).read S (β ∘ v) =
    β ((ledgerRawOfCoefficients x.val).read R v)
  rw [ledger_p_app, ledger_p_app]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Function.comp_apply, map_add, map_mul]

/-- 構成14.10c。状態と外部入力を同時に運ぶと、例8.7の両操作と可換する。 -/
theorem mapSemantic_step (β : R →+* S) (D : LedgerLinearData R)
    (op : CopyingLedgerExamples.OperationName.{u}) (v : Fin 2 → R) (a : R) :
    (mapSemantic β D).val.step S op (β ∘ v) (β a) = β ∘ D.val.step R op v a := by
  obtain ⟨x, rfl⟩ := ledgerLinearEquiv.surjective D
  rw [mapSemantic_ledgerLinearEquiv]
  change (ledgerRawOfCoefficients (β ∘ x.val)).step S op (β ∘ v) (β a) =
    β ∘ (ledgerRawOfCoefficients x.val).step R op v a
  cases op <;> simp only [LedgerRawData.step, ledger_i_app, ledger_j_app]
  all_goals
    funext k
    fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail]

end SHIGURE.Transport.Constraint.Ledger
