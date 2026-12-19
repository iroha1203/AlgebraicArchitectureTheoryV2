import Formal.SHIGURE.Part5.Diagnostics.GlobalRow

/-!
# 定理16.25　大域一次比較の同型判定と欠損

## Implementation notes

式(16.25a) の核の同型と余核の短完全列から二つの帰結を導く。
核や余核が零であることは `Subsingleton` で表し、無限次元でも同型を判定できるようにする。
欠損の計算では短完全列の分裂を選ばず、射影の次元定理を使う。
-/

namespace SHIGURE.Diagnostic.Gluing.Global

open Defect

variable {k A B C D Z : Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    [AddCommGroup Z] [Module k Z]
    (q : A →ₗ[k] B) (u : C →ₗ[k] D) (e : u.ker ≃ₗ[k] q.ker)
    (j : Coker q →ₗ[k] Coker u) (p : Coker u →ₗ[k] Z)
    (hj : Function.Injective j) (h : Function.Exact j p) (hp : Function.Surjective p)

include e hj h hp

/-- 定理16.25 の同型判定。局所比較の同型から式(16.25a) で得た核の同型 `e` と
余核の短完全列 `j, p` を使い、大域比較 `u` の全単射性を `q` と `Z` で判定する。 -/
theorem criterion : Function.Bijective u ↔ Function.Bijective q ∧ Subsingleton Z := by
  have hi := e.toEquiv.subsingleton_congr
  rw [Submodule.subsingleton_iff_eq_bot, Submodule.subsingleton_iff_eq_bot,
    LinearMap.ker_eq_bot, LinearMap.ker_eq_bot] at hi
  have hs : Subsingleton (Coker u) ↔ Subsingleton (Coker q) ∧ Subsingleton Z := by
    constructor
    · intro hu
      exact ⟨hj.subsingleton, hp.subsingleton⟩
    · rintro ⟨hq, hz⟩
      have surj : Function.Surjective j := fun x => (h x).mp (Subsingleton.elim _ _)
      exact surj.subsingleton
  rw [Submodule.Quotient.subsingleton_iff, Submodule.Quotient.subsingleton_iff,
    LinearMap.range_eq_top, LinearMap.range_eq_top] at hs
  rw [Function.Bijective, Function.Bijective, hi, hs, and_assoc]

/-- 定理16.25 の欠損公式。式(16.25a) の核の同型と余核の短完全列を用いる。
本文の有限次元性は射影の始域を有限次元にするために大域比較の終域 `D` にだけ課す。 -/
theorem count [FiniteDimensional k D] :
    defect u = (Module.finrank k q.ker, Module.finrank k (Coker q) + Module.finrank k Z) := by
  have hd := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp, finrank_top, h.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj hj, add_comm] at hd
  exact Prod.ext e.finrank_eq hd.symm

end SHIGURE.Diagnostic.Gluing.Global
