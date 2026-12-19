import Formal.SHIGURE.Part5.Diagnostics.ConeSequence

/-!
# 第16章 §16.2　写像錐の長完全列の短縮

## Implementation notes

写像錐のコホモロジーを中央に置く連続する四射を取り、両端の比較射の余核と核を使う。
中央の二射を像に分解する方法では、本文の余核と核への同型を別途選ぶ必要がある。
ここでは余核と核の普遍性から直接二射を作り、元の包含と射影との対応を残す。
診断複体の係数加群の圏がアーベル圏であることは Mathlib のインスタンスで得られる。
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

noncomputable section
namespace SHIGURE.Diagnostic.Cone

variable {C : Type*} [Category* C] [Abelian C] {A B M X Y : C}
  (a : A ⟶ B) (b : B ⟶ M) (c : M ⟶ X) (d : X ⟶ Y)
  (hab : a ≫ b = 0) (hbc : b ≫ c = 0) (hcd : c ≫ d = 0)

/-- 第16章 §16.2 の低次数二列に共通する短複体。
長完全列で隣り合う射の合成が零であることだけを使って両端を取り替える。 -/
def reduced : ShortComplex C :=
  ShortComplex.mk (cokernel.desc a b hab) (kernel.lift d c hcd) (by
    rw [← cancel_epi (cokernel.π a), ← assoc, cokernel.π_desc, comp_zero,
      ← cancel_mono (kernel.ι d), assoc, kernel.lift_ι, hbc, zero_comp])

/-- §16.2 の `reduced` の左の射を同定する補題。合成零 `hab` により包含が余核を経由する。 -/
theorem π_reduced_f : cokernel.π a ≫ (reduced a b c d hab hbc hcd).f = b :=
  cokernel.π_desc a b hab

/-- §16.2 の `reduced` の右の射を同定する補題。合成零 `hcd` により射影が核を経由する。 -/
theorem reduced_g_ι : (reduced a b c d hab hbc hcd).g ≫ kernel.ι d = c :=
  kernel.lift_ι d c hcd

/-- 第16章 §16.2 の低次数二列を導く短縮補題。写像錐の長完全列の三か所の完全性から、
両側で単射性と全射性を得て、中央の完全性を余核射と核包含に沿って移す。 -/
theorem reduced_short
    (left : (ShortComplex.mk a b hab).Exact)
    (mid : (ShortComplex.mk b c hbc).Exact)
    (right : (ShortComplex.mk c d hcd).Exact) :
    (reduced a b c d hab hbc hcd).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ left.mono_cokernelDesc right.epi_kernelLift
  let T := ShortComplex.mk b (kernel.lift d c hcd) (by
    rw [← cancel_mono (kernel.ι d), assoc, kernel.lift_ι, hbc, zero_comp])
  let α : T ⟶ ShortComplex.mk b c hbc :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := kernel.ι d
      comm₁₂ := by simp [T]
      comm₂₃ := by simp [T] }
  let β : T ⟶ reduced a b c d hab hbc hcd :=
    { τ₁ := cokernel.π a
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [T, reduced]
      comm₂₃ := by simp [T, reduced] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono β).mp
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).mpr mid)

end SHIGURE.Diagnostic.Cone
