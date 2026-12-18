import Formal.SHIGURE.Part5.Transport.LinearFormula

/-!
# 定理14.2　翻訳に現れる交差と核

## Implementation notes

命題14.16 の線形式の構文に沿って、指定した環射についてだけ検査を課す。
関係や部分操作の定義域として名前を参照する場合は、商写像の核により
その部分加群を表す。射影像と商写像の核の比較には右完全性で足りる。
-/

universe u
noncomputable section
namespace SHIGURE.LinearDomain.Formula
open scoped TensorProduct

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  {M : ModuleCat.{u} R}

/-- 現れた各核と各交差が、固定した係数変更と交換するという定理14.2の条件。 -/
def Compatible : {X : ModuleCat.{u} R} → Formula X → Prop
  | _, .equal f g =>
    (LinearMap.ker (f - g)).baseChange S = LinearMap.ker ((f - g).baseChange S)
  | _, @Formula.allOf _ _ _ ι _ p =>
    ((⨅ j : ι, (p j).solutions).baseChange S = ⨅ j : ι, (p j).solutions.baseChange S) ∧
      ∀ j : ι, Compatible (p j)
  | _, .existsIn _ p => Compatible p

/-- 名前で指定した部分加群の式。 -/
def named (U : Submodule R M) : Formula M :=
  .equal (N := ModuleCat.of R (M ⧸ U)) U.mkQ 0

/-- 名前の解釈は元の部分加群そのものである。 -/
theorem solutions_named (U : Submodule R M) : (named U).solutions = U := by
  rw [named, solutions, sub_zero, Submodule.ker_mkQ]

/-- 名前だけの対応では、非平坦な環射でも新たな核の検査を要しない。 -/
theorem compatible_named (U : Submodule R M) : Compatible S (named U) := by
  rw [named, Compatible, sub_zero, Submodule.ker_mkQ, Intersection.ker_mkQ_baseChange]

/-- 平坦な変更ならば、各段階で検査が通る。 -/
theorem compatible_of_flat [Module.Flat R S] (p : Formula M) : Compatible S p := by
  induction p with
  | equal f g => rw [Compatible, ker_baseChange]
  | allOf p ih => exact ⟨baseChange_iInf S (fun j => (p j).solutions), ih⟩
  | existsIn W p ih => exact ih

/-- 検査が通る翻訳では、元の解の像と変更した式の解が一致する。 -/
theorem compare_solutions (p : Formula M) (h : Compatible S p) :
    p.solutions.baseChange S = p.extended S := by
  induction p with
  | equal f g =>
    rw [solutions, extended, ← LinearMap.baseChange_sub]
    exact h
  | allOf p ih =>
    rw [solutions, extended, h.1]
    exact iInf_congr fun j => ih j (h.2 j)
  | existsIn W p ih => rw [solutions, extended, baseChange_map, ih h]

end SHIGURE.LinearDomain.Formula
