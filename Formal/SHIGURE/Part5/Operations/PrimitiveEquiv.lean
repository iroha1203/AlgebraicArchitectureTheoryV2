import Formal.SHIGURE.Part5.Operations.PrimitiveBasis
import Formal.SHIGURE.Part5.Operations.PrimitiveLabel
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# 構成16.12　定理16.13 の係数同型

## Implementation notes

差による商の成分基底をラベルで添字付け直す。その線形写像が構成16.12 の読取射そのものであることを原始操作で確認する。
-/

open Finsupp
universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} (D : ReadingData S L W)
  (R : L × S → L × S → Prop)

variable (h : Preserves D R)

/-- 構成16.12 のラベル保存の下で、任意のラベルの単位座標を原始操作で実現できる。 -/
theorem exists_unit (a : Label D.value) :
    ∃ p, ∀ b, readout D R h (step R p) b = by classical exact if b = a then 1 else 0 := by
  obtain ⟨p,rfl⟩ := label_surjective D a
  exact ⟨p,readout_step D R h p⟩

variable [Finite (Label D.value)] (hc : Complete D R)

/-- 定理16.13 の係数同型。定義16.1 の発生ラベルの有限性、構成16.12 のラベル保存、
定理16.13 の関係完全性から構成する。 -/
def readEquiv : Moves R ≃ₗ[ℤ] (Label D.value → ℤ) :=
  componentEquiv R ≪≫ₗ Finsupp.domLCongr (labelEquiv D R h hc) ≪≫ₗ linearEquivFunOnFinite ℤ ℤ _

/-- 定理16.13 の係数同型が構成16.12 の整数読取射を誘導する。 -/
theorem readEquiv_map : (readEquiv D R h hc).toLinearMap = readout D R h := by
  classical
  refine moves_ext R fun p => ?_
  ext a
  rw [LinearEquiv.coe_coe,readEquiv,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    componentEquiv_step,domLCongr_single,labelEquiv_mk,linearEquivFunOnFinite_single,
    Pi.single_apply,readout_step]

/-- 定理16.13 の係数同型での逆変換は元の読取値を戻す。 -/
theorem readout_symm (z : Label D.value → ℤ) :
    readout D R h ((readEquiv D R h hc).symm z) = z := by
  rw [← readEquiv_map D R h hc]
  exact LinearEquiv.apply_symm_apply _ _

end SHIGURE.Diagnostic.Operation
