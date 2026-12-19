import Formal.SHIGURE.Part5.Diagnostics.LawRead
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# 構成16.12　原始操作と係数群

## Implementation notes

関係の向き、反射性、推移性を入力に課さない。係数群では指定した差で割り、発生ラベルの等しさは別に扱う。
-/

open Finsupp
universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} (D : ReadingData S L W)
  (R : L × S → L × S → Prop)

/-- 構成16.12 の原始操作が発生させる定義16.1 のラベル。 -/
def label (p : L × S) : Label D.value := ⟨p.1, D.value p.1 p.2, p.2, rfl⟩

/-- 構成16.12 の発生ラベルはすべて原始操作に由来する。 -/
theorem label_surjective : Function.Surjective (label D) := by
  rintro ⟨l, _, s, rfl⟩
  exact ⟨(l,s),rfl⟩

/-- 構成16.12 のラベル保存条件。 -/
def Preserves : Prop := ∀ p q, R p q → label D p = label D q

/-- 定理16.13 の関係完全性。有限ジグザグは関係の同値閉包で表す。 -/
def Complete : Prop := ∀ p q, label D p = label D q → Relation.EqvGen R p q

/-- 構成16.12 の原始関係が生成する差の部分加群。 -/
def differences : Submodule ℤ (L × S →₀ ℤ) :=
  Submodule.span ℤ {x | ∃ p q, R p q ∧ x = single p 1 - single q 1}

/-- 構成16.12 の実際の操作の係数群。 -/
abbrev Moves := (L × S →₀ ℤ) ⧸ differences R

/-- 構成16.12 の一回の操作。 -/
def step (p : L × S) : Moves R := (differences R).mkQ (single p 1)

/-- 構成16.12 の指定した関係は商で同じ操作を与える。 -/
theorem step_eq {p q : L × S} (h : R p q) : step R p = step R q := by
  apply sub_eq_zero.mp
  rw [step,step,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨p,q,h,rfl⟩

end SHIGURE.Diagnostic.Operation
