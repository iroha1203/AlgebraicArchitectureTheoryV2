import Formal.SHIGURE.Part5.Transport.Normalize
import Formal.SHIGURE.Part5.Transport.LedgerComparison

/-!
# 定理15.4　台帳の全体と像

## Implementation notes

整数の分割台帳で、恒等正規化と第二成分をまとめる正規化の可逆性を比較する。
-/

open CategoryTheory CategoryTheory.Idempotents
noncomputable section
namespace SHIGURE.Transport.Normalization
open Account

/-- 定理15.4(2) の正例。例14.8 の分割台帳で正規化を恒等に取る。 -/
theorem unchanged : IsIso (beta (Iso.refl (splitObject ℤ)) (𝟙 _)) :=
  (beta_isIso_iff _ _ (Category.id_comp _)).mpr rfl

/-- 定理15.4(2) の負例。例14.8 の第二成分をまとめる比較は分割台帳の全体では非可逆。 -/
theorem collected : ¬ IsIso (beta (Iso.refl (splitObject ℤ)) (change ℤ)) := by
  intro h
  have e := (beta_isIso_iff _ _ (change_twice (R := ℤ))).mp h
  have v := congrArg (fun f : splitObject ℤ ⟶ splitObject ℤ =>
    (show ℤ × ℤ from f.left (0, 1)).2) e
  exact (zero_ne_one : (0 : ℤ) ≠ 1) v

/-- 定理15.4(3) の適用例。例14.8 の冪等性により同じ比較が像の間では可逆。 -/
theorem collected_on_image :
    (imageIso (Iso.refl (splitObject ℤ)) (change ℤ) (change_twice (R := ℤ))).hom.f =
      change ℤ := Category.id_comp _

end SHIGURE.Transport.Normalization
