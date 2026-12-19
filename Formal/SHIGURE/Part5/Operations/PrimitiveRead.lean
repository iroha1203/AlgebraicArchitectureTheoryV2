import Formal.SHIGURE.Part5.Operations.Primitive

/-!
# 構成16.12　関係に沿った読取射

## Implementation notes

各操作の像を線形に延長し、差が消えることを使って商からの射を作る。診断に用いる射はラベル保存だけで定まる。
-/

open Finsupp
universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} (D : ReadingData S L W)
  (R : L × S → L × S → Prop)

variable {A : Type*} [AddCommGroup A] [Module ℤ A]

/-- 構成16.12 の整数和の評価。関係が指定する差を消す割当てを使う。 -/
def extend (f : L × S → A) (h : ∀ p q, R p q → f p = f q) : Moves R →ₗ[ℤ] A :=
  (differences R).liftQ (linearCombination ℤ f) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,q,hpq,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,linearCombination_single,
      linearCombination_single,one_smul,one_smul,h p q hpq,sub_self])

/-- 構成16.12 の延長は生成元で指定値をとる。 -/
theorem extend_step (f : L × S → A) (h : ∀ p q, R p q → f p = f q) (p : L × S) :
    extend R f h (step R p) = f p := by
  change linearCombination ℤ f (single p 1) = _
  rw [linearCombination_single,one_smul]

/-- 構成16.12 のラベル基底への整数値読取射。 -/
def readout (h : Preserves D R) : Moves R →ₗ[ℤ] (Label D.value → ℤ) := by
  classical
  exact extend R (fun p => Pi.single (label D p) 1)
    (fun p q h' => congrArg (fun a => Pi.single a 1) (h p q h'))

/-- 構成16.12 の生成元はそのラベルの単位座標に写る。 -/
theorem readout_step (h : Preserves D R) (p : L × S) (a : Label D.value) :
    readout D R h (step R p) a = by classical exact if a = label D p then 1 else 0 := by
  classical
  rw [readout,extend_step,Pi.single_apply]

end SHIGURE.Diagnostic.Operation
