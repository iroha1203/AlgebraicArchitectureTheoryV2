import Formal.SHIGURE.Part5.Diagnostics.ScalarTranspose
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# 構成16.28　診断複体の全次数の整数基底

## Implementation notes

各セルの出現はラベルと可視セルの組で表す。定理C.5 の調和射影にはこれを有限添字に並べ替えた基底を渡す。台の外側は空基底を与え、任意の整数次数で同じ判定を使えるようにする。
-/

open CategoryTheory Module
open scoped Classical
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Input
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)

/-- 構成16.28 の整数基底。定義16.1 の有限ラベルと可視セルの有限性から構成する。 -/
def visibleBases (k : ℤ) : Σ d : ℕ, Basis (Fin d) ℤ ((P.complex ℤ).X k) := by
  letI := P.finite_labels
  by_cases h₀ : k = 0
  · subst k
    exact ⟨_, (visibleBasis ℤ (fun a => (P.visible a).V)).reindex (Finite.equivFin _)⟩
  by_cases h₁ : k = 1
  · subst k
    exact ⟨_, (visibleBasis ℤ (fun a => (P.visible a).E)).reindex (Finite.equivFin _)⟩
  by_cases h₂ : k = 2
  · subst k
    exact ⟨_, (visibleBasis ℤ (fun a => (P.visible a).F)).reindex (Finite.equivFin _)⟩
  haveI := ModuleCat.subsingleton_of_isZero (P.outside ℤ k h₀ h₁ h₂)
  exact ⟨0, Basis.empty _⟩

/-- 構成16.28 で定義16.1 の整数係数の診断複体は各次数で有限自由。 -/
theorem visible_finite_free (k : ℤ) :
    Module.Finite ℤ ((P.complex ℤ).X k) ∧ Module.Free ℤ ((P.complex ℤ).X k) :=
  ⟨Module.Finite.of_basis (P.visibleBases k).2, Module.Free.of_basis (P.visibleBases k).2⟩

end SHIGURE.Diagnostic.Input
