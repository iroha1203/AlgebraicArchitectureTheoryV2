import Formal.SHIGURE.Part5.Diagnostics.TransCompare
import Formal.SHIGURE.Part5.Diagnostics.DefectDimension

/-!
# 定理16.6　原始比較の核と余核の次元

## Implementation notes

定理16.3 を適用するため、一次コホモロジーの有限次元性を細辺の有限性から得る。
順像係数側では評価の単射性を使えば、各連結成分を数えずに同じ有限次元性が従う。
余核の次元は相殺写像の階数が零になることと五項列の同型から計算し、
余核の短完全列の分裂を選ばずに局所ファイバーの寄与を取り出す。
-/

open Module
universe u
namespace SHIGURE.Diagnostic.Image

/-- 定理16.6 の余核の次元公式に使う定理16.3 の特殊化。
後段が単射なら相殺写像の始域は零であり、終域の有限次元性が中間項にも移る。 -/
private theorem finrank_coker_comp_of_injective {X Y Z : Type*}
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z]
    (f : X →ₗ[ℚ] Y) (g : Y →ₗ[ℚ] Z) (hg : Function.Injective g) :
    finrank ℚ (Defect.Coker (g.comp f)) =
      finrank ℚ (Defect.Coker f) + finrank ℚ (Defect.Coker g) := by
  haveI := FiniteDimensional.of_injective g hg
  haveI : Subsingleton g.ker :=
    Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hg)
  have h : Defect.cancel f g = 0 := Subsingleton.elim _ _
  have e := Defect.finrank_coker_comp_add_rank f g
  rw [Defect.rank, LinearMap.range_eq_bot.mpr h, finrank_bot, add_zero] at e
  exact e

variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 証明第4段の核の次元公式。命題16.2 の適合条件の下で
構成16.5 の原始比較と係数比較の核の等号を使う。 -/
theorem finrank_ker_T :
    finrank ℚ (LinearMap.ker (T m hm)) = finrank ℚ (LinearMap.ker (a m hm)) := by
  rw [ker_T]

/-- 定理16.6 証明第4段の余核の次元公式。命題16.2 の適合条件の下で、
定義16.1 の有限セル系から得る有限次元性と五項列の余核同型を使う。 -/
theorem finrank_coker_T :
    finrank ℚ (Defect.Coker (T m hm)) =
      finrank ℚ (Defect.Coker (a m hm)) + finrank ℚ (LinearMap.ker (τ m hm)) := by
  haveI : FiniteDimensional ℚ ((K.cochains ℚ).X 1) := by
    change FiniteDimensional ℚ (K.E → ℚ)
    infer_instance
  haveI : FiniteDimensional ℚ ((K.cochains ℚ).homology 1) :=
    Module.Finite.of_surjective (classOf (K.cochains ℚ) 1)
      (classOf_surjective (K.cochains ℚ) 1)
  rw [T_eq, finrank_coker_comp_of_injective _ _ (b_injective m hm)]
  exact congrArg (_ + ·) (cokerBEquiv m hm).finrank_eq

end SHIGURE.Diagnostic.Image
