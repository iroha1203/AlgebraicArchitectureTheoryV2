import Formal.SHIGURE.Part5.Operations.PrimitiveEquiv
import Mathlib.Logic.Relation

/-!
# 構成16.12　原始操作の同一性

## Implementation notes

商で二操作が一致することと、指定関係で両者が結ばれることを区別なく使えるようにする。ラベル保存の下で読取射の単射性から関係完全性を取り出せる。
-/

open Finsupp
universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} (D : ReadingData S L W)
  (R : L × S → L × S → Prop)

/-- 構成16.12 の差で割った商では、有限ジグザグで結ばれた操作だけが一致する。 -/
theorem step_eq_iff (p q : L × S) :
    step R p = step R q ↔ Relation.EqvGen R p q := by
  classical
  rw [← (componentEquiv R).injective.eq_iff,componentEquiv_step,componentEquiv_step]
  constructor
  · intro e
    apply Quot.eqvGen_exact
    by_contra h
    have a := DFunLike.congr_fun e (Quot.mk R p)
    rw [single_eq_same,single_eq_of_ne h] at a
    exact one_ne_zero a
  · intro h
    rw [Quot.eqvGen_sound h]

/-- 定理16.13 の関係完全性は整数読取射の単射性に必要。ラベル保存以外を使わない。 -/
theorem complete_of_injective (h : Preserves D R)
    (hi : Function.Injective (readout D R h)) : Complete D R := by
  intro p q e
  apply (step_eq_iff R p q).mp
  apply hi
  ext a
  rw [readout_step,readout_step,e]

/-- 定理16.13 の関係完全性を読取射の単射性で特徴づける。発生ラベルは定義16.1 で有限。 -/
theorem readout_injective_iff [Finite (Label D.value)] (h : Preserves D R) :
    Function.Injective (readout D R h) ↔ Complete D R := by
  refine ⟨complete_of_injective D R h,fun hc => ?_⟩
  rw [← readEquiv_map D R h hc]
  exact (readEquiv D R h hc).injective

end SHIGURE.Diagnostic.Operation
