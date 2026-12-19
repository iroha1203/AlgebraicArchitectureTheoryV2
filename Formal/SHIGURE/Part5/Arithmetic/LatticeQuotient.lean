import Formal.SHIGURE.Part5.Arithmetic.LatticeSaturated
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# 定理C.7　部分格子の指数と商の位数

## Implementation notes

定理C.7 の微分像 `D` とその飽和 `B` は、補題C.6 で体積を比較するために同じ周囲の群
`E` の部分群として扱う。コホモロジー類を与える写像の核をまず `E` の中で `D` と同定し、
次に `B` の中で商を取る。位数だけでなく、どの代表元がどの類を与えるかを同型に残す。
-/

open Submodule
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice

variable {E H : Type*} [AddCommGroup E] [AddCommGroup H] {D B : Submodule ℤ E}
    (h : D ≤ B) (f : B →ₗ[ℤ] H) (hk : ∀ x : B, f x = 0 ↔ x.val ∈ D)
    (hs : Function.Surjective f)

include h hk in
/-- 定理C.7 の商の同定に使う核の計算。本文で微分像はその飽和に含まれ、
コホモロジー類が零になる条件は代表元が微分像に属すること。 -/
theorem map_ker_subtype_eq : (LinearMap.ker f).map B.subtype = D := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hk y).mp (LinearMap.mem_ker.mp hy)
  · intro hx
    exact ⟨⟨x, h hx⟩, LinearMap.mem_ker.mpr ((hk _).mpr hx), rfl⟩

/-- 定理C.7 の飽和した微分像を微分像で割った商の同定。本文のねじれ群への
全射と零類の条件を入力とし、包含から得た `map_ker_subtype_eq` に第一同型定理を適用する。 -/
def latticeQuotientEquiv : (B ⧸ D.comap B.subtype) ≃ₗ[ℤ] H :=
  (Submodule.quotEquivOfEq _ (LinearMap.ker f) (by
    rw [← map_ker_subtype_eq h f hk, comap_map_eq_of_injective B.injective_subtype])).trans
      (f.quotKerEquivOfSurjective hs)

/-- 定理C.7 の商同型の計算式。包含、零類の条件、全射性は `latticeQuotientEquiv`
と共通で、商の各代表元はもとの写像が与える類に移る。 -/
theorem latticeQuotientEquiv_apply_mk (x : B) :
    latticeQuotientEquiv h f hk hs (Submodule.Quotient.mk x) = f x := rfl

include h hk hs in
/-- 定理C.7 で補題C.6 の指数をねじれ群の位数に置き換える補題。
微分像の包含、零類の条件、全射性は本文の商の同定に由来する。 -/
theorem relIndex_eq_card :
    D.toAddSubgroup.relIndex B.toAddSubgroup = Nat.card H :=
  Nat.card_congr (latticeQuotientEquiv h f hk hs).toEquiv

end SHIGURE.IntegerRegulator.Lattice
