import Formal.SHIGURE.Part5.Arithmetic.Residue

/-!
# 定理C.5　素数冪条件の有限添字による表示

## Implementation notes

`ZMod.equivPi` と同じ `g.primeFactors` を使うと、合同解を `crtLift` に直接渡せる。
素数と指数の組を別に列挙せず、整除と非整除から指数が `g.factorization p` に
一致することを示す。法に関する述語を任意に取り、合同解の存在と類の零性に共用する。
-/

namespace SHIGURE.IntegerRegulator

/-- 定理C.5 の `primePart` 用の補題。有限個の法の検査と本文の全ての
`p^α ∥ g` での検査を同定する。法の非零性は補題C.4 の `modulus_pos` から従い、
素数性、指数の正値性、整除と非整除は定理C.5 の記法の定義に由来する。 -/
theorem primePart_iff (g : ℕ) (hg : g ≠ 0) (P : ℕ → Prop) :
    (∀ p : g.primeFactors, P (primePart g p)) ↔
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ g → ¬ p ^ (α + 1) ∣ g → P (p ^ α) := by
  constructor
  · intro h p α hp hα hd hn
    have he : α = g.factorization p :=
      le_antisymm ((hp.pow_dvd_iff_le_factorization hg).mp hd)
        (le_of_not_gt fun hl => hn ((hp.pow_dvd_iff_le_factorization hg).mpr hl))
    have hdg : p ∣ g := (hp.dvd_iff_one_le_factorization hg).mpr (he ▸ hα)
    rw [he]
    exact h ⟨p, hp.mem_primeFactors hdg hg⟩
  · intro h p
    obtain ⟨hp, hd⟩ := (Nat.mem_primeFactors_of_ne_zero hg).mp p.property
    exact h p (g.factorization p) hp (hp.factorization_pos_of_dvd hg hd)
      (Nat.ordProj_dvd g p) (Nat.pow_succ_factorization_not_dvd hg hp)

/-- 定理C.5 の法が 1 の場合の `primePart` 用の補題。
本文の空条件は素因数集合が空であることから従い、述語への仮定は要らない。 -/
theorem forall_primePart_one (P : ℕ → Prop) :
    ∀ p : (1 : ℕ).primeFactors, P (primePart 1 p) := by
  intro p
  have hp := p.property
  simp at hp

end SHIGURE.IntegerRegulator
