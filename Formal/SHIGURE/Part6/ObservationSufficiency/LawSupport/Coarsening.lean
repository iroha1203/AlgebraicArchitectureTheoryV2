import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Safe
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Comparison

/-!
# 定理20.13 の構成20.8 への特殊化

## Implementation notes

有限表から生成した商 reading、空の面を持つセル系、命題16.2 の対応を代入する。
これによりラベルのない支持比較と、有限計算に使う余核の比較の両方について
全十分 Law 族の判定を得る。
-/

namespace SHIGURE.Coarsening.Table

open CategoryTheory Diagnostic HomologicalComplex LawSupport
universe u
noncomputable section

variable (M : Table.{u}) (R : M.Candidate)

/-- 構成20.8 の候補が与える定理20.13 の原始比較。 -/
def primitive : Primitive M.S M.T R.1.Class M.cells (M.quotient R).cells where
  fine := M.read
  coarse := (M.quotient R).read
  fine_surj := M.surj
  coarse_surj := (M.quotient R).surj
  ρ := R.1.proj
  factor := rfl
  left := M.supports
  right := (M.quotient R).supports
  left_mono := M.supports_mono
  right_mono := (M.quotient R).supports_mono
  cells := M.projection R
  compatible := M.projection_compatible R
  maps := M.projection_maps R

/-- 式 (20.4) は定理20.13 の支持比較そのもの。 -/
theorem primitive_u (A : Set R.1.Class) :
    (M.primitive R).u ℚ A = M.compareComplex R A := rfl

/-- 構成20.8 の安全性と定理20.13 の安全性は同値。 -/
theorem safe_iff_primitive : M.Safe R ↔ (M.primitive R).Safe ℚ :=
  (M.safe_iff_homologyMap R).trans ((M.primitive R).safe_iff_isIso ℚ).symm

/-- 定理20.13 の特殊化。構成20.8 の安全な候補は全十分 Law 族の判定をちょうど満たす。 -/
theorem safe_iff_laws.{t,j} :
    M.Safe R ↔ ∀ (L : Type u) [Finite L] (W : L → Type t) (D : ReadingData.{u,t,j} M.S L W)
      (h : Sufficient D.value (M.quotient R).read),
        IsIso (homologyMap ((M.primitive R).lawMap ℚ D h) 1) :=
  (M.safe_iff_primitive R).trans ((M.primitive R).safe_iff_all ℚ)

end
end SHIGURE.Coarsening.Table
