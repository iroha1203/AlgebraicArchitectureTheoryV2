import Formal.SHIGURE.Part5.Arithmetic.PeriodBound

/-!
# 命題C.9　最大値の正値性と調和空間の消滅

## Implementation notes

非空基底では基底元の非零性を整数の段階で取り出す。空基底では、各整数閉元の調和射影が零になることと射影格子の全格子性から、実調和空間が零であることを導く。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic SHIGURE.Diagnostic.Period
namespace Period

open TensorProduct
variable {C : CochainComplex (ModuleCat.{u} ℤ) ℤ} (G : Metric C) (n : ℤ)

variable {ι : Type*} (c : ι → Cycle C n)
    (b : Basis ι ℤ (FreePart C n)) (hb : ∀ i, freeClass C n (c i) = b i)
include hb

/-- 命題C.9 の β 正の場合の L は正である。基底代表の延長が零なら元のサイクルが零になる。 -/
theorem maxNorm_pos [Fintype ι] [Nonempty ι] : 0 < maxNorm G n c := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine lt_of_lt_of_le (norm_pos_iff.mpr ?_) (norm_le_maxNorm G n c i)
  intro he
  have hc : c i = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have h := congrArg (fun f : G.Space n →L[ℝ] ℝ => f (embed C n (G.coord n) x)) he
    dsimp only at h
    rw [form_apply, embed_apply, LinearEquiv.symm_apply_apply, realCycle_apply,
      ContinuousLinearMap.zero_apply] at h
    exact Int.cast_eq_zero.mp h
  exact b.ne_zero i ((hb i).symm.trans (by rw [hc, map_zero]))

/-- 命題C.9 の β 零の場合には実調和空間も零である。定理C.7 の射影格子を用いる。 -/
theorem harmonic_eq_bot [IsEmpty ι] :
    Hodge.harmonic (G.d (n-1) n) (G.d n (n+1)) = ⊥ := by
  let H := Hodge.harmonic (G.d (n-1) n) (G.d n (n+1))
  have h : (⊤ : Submodule ℝ H) ≤ ⊥ := by
    have ht : Submodule.span ℝ (↑(G.projected n) : Set H) = ⊤ := IsZLattice.span_top
    rw [← ht, G.projected_eq n]
    apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    exact vanished G n c b hb z
  apply Submodule.subsingleton_iff_eq_bot.mp
  exact ⟨fun x y => (show x = 0 from h (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ H))).trans
    (show y = 0 from h (Submodule.mem_top : y ∈ (⊤ : Submodule ℝ H))).symm⟩

end Period

end SHIGURE.IntegerRegulator
