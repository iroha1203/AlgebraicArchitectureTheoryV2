import Formal.SHIGURE.Part5.Diagnostics.TransBase

/-!
# 定理16.6　適合空間を通る五項完全列

## Implementation notes

構成16.5 の比較に対し、短完全列の一次の項を `relationEquiv` で適合空間に移す。
余核は定理16.3 の射影と合成できるよう像による商で表し、補空間の選択を避けるため
`toR` の第一同型定理を用いる。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の細側の一次における完全性。命題16.2 の適合条件から得た
退化部分への制限の核を、適合空間への同型で保つ。 -/
theorem range_b_eq_ker_toR :
    LinearMap.range (b m hm) = LinearMap.ker (toR m hm) :=
  (range_b m hm).trans ((relationEquiv m hm).ker_comp (restrictH m hm)).symm

/-- 定理16.6 の適合空間における完全性。構成16.5 の比較に対する
短完全列の連結射と `τ` の一致を用いる。 -/
theorem range_toR_eq_ker_τ :
    LinearMap.range (toR m hm) = LinearMap.ker (τ m hm) := by
  ext r
  obtain ⟨x, rfl⟩ := (relationEquiv m hm).surjective r
  have e : x ∈ LinearMap.range (restrictH m hm) ↔ connect m hm x = 0 := by
    rw [range_restrictH, LinearMap.mem_ker]
    rfl
  rw [LinearMap.mem_ker, τ_relation, ← e]
  constructor
  · rintro ⟨y, h⟩
    exact ⟨y, (relationEquiv m hm).injective h⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, toR_apply m hm y⟩

/-- 定理16.6 の順像係数の二次における完全性。構成16.5 の比較から得る
連結射の像は、定義域を適合空間に移しても保たれる。 -/
theorem range_τ_eq_ker_evalH₂ :
    LinearMap.range (τ m hm) = LinearMap.ker (evalH₂ m hm) :=
  (LinearMap.range_comp_of_range_eq_top (connect m hm) (relationEquiv m hm).symm.range).trans
    (range_connect m hm)

/-- 定理16.6 の五項完全列。命題16.2 の適合条件を満たす粗細セル比較に対し、
構成16.5 の有理係数で、左端の単射性と中間三項の完全性をまとめる。 -/
theorem five_term_exact :
    Function.Injective (b m hm) ∧
    LinearMap.range (b m hm) = LinearMap.ker (toR m hm) ∧
    LinearMap.range (toR m hm) = LinearMap.ker (τ m hm) ∧
    LinearMap.range (τ m hm) = LinearMap.ker (evalH₂ m hm) :=
  ⟨b_injective m hm, range_b_eq_ker_toR m hm, range_toR_eq_ker_τ m hm,
    range_τ_eq_ker_evalH₂ m hm⟩

/-- 定理16.6 証明第4段の余核同型。構成16.5 の比較について、細側での
完全性と適合空間での完全性から制限の誘導する同型を得る。 -/
def cokerBEquiv :
    ((K.cochains ℚ).homology 1 ⧸ LinearMap.range (b m hm)) ≃ₗ[ℚ] LinearMap.ker (τ m hm) :=
  Submodule.quotEquivOfEq _ _ (range_b_eq_ker_toR m hm) ≪≫ₗ
    (toR m hm).quotKerEquivRange ≪≫ₗ LinearEquiv.ofEq _ _ (range_toR_eq_ker_τ m hm)

/-- 定理16.6 の `cokerBEquiv` の代表元公式。構成16.5 の細側の任意の一次類に対し、
商に降ろす前の制限で同型の値を計算できる。 -/
theorem cokerBEquiv_apply (x : (K.cochains ℚ).homology 1) :
    (cokerBEquiv m hm (Submodule.Quotient.mk x)).val = toR m hm x := rfl

/-- 定理16.6 の同型判定に使う評価の全射条件。命題16.2 の適合条件のもとで
五項列の中央の射が零となる条件を、その前後の完全性から読み取る。 -/
theorem b_surjective_iff_τ_injective :
    Function.Surjective (b m hm) ↔ Function.Injective (τ m hm) := by
  rw [← LinearMap.range_eq_top, range_b_eq_ker_toR, LinearMap.ker_eq_top,
    ← LinearMap.ker_eq_bot, ← range_toR_eq_ker_τ, LinearMap.range_eq_bot]

end SHIGURE.Diagnostic.Image
