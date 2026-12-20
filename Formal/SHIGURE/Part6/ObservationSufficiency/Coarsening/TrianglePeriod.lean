import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Triangle
import Mathlib.LinearAlgebra.Pi

/-!
# 例20.10　巡回和による三角形と逆向き二辺の H¹

## Implementation notes

両方のグラフで巡回和の核が零次微分の像に等しいことを、頂点での累積和で証明する。
有理数体との線形同値をそれぞれ作るので、次元の一致だけを使う方法と異なり
式 (20.4) の誘導射がどの元をどの元に送るかも検証できる。
-/

namespace SHIGURE.Coarsening.Triangle

open Diagnostic

noncomputable section

/-- 例20.10 の二つのグラフで用いる周期による余核の同定。 -/
private def periodEquiv {K : Cells} (p : (K.E → ℚ) →ₗ[ℚ] ℚ)
    (hz : ∀ z, p z = 0 ↔ ∃ x, K.d0 ℚ x = z) (hs : Function.Surjective p) :
    Coker K ≃ₗ[ℚ] ℚ :=
  let f : Coker K →ₗ[ℚ] ℚ :=
    (LinearMap.range (K.d0 ℚ)).liftQ p (fun z h => (hz z).mpr h)
  LinearEquiv.ofBijective f (by
    constructor
    · intro a b h
      obtain ⟨x, rfl⟩ := classOf_surjective K a
      obtain ⟨y, rfl⟩ := classOf_surjective K b
      apply (classOf_eq x y).mpr
      rw [← hz, map_sub, sub_eq_zero]
      exact h
    · intro q
      obtain ⟨z, hz⟩ := hs q
      exact ⟨classOf K z, hz⟩)

/-- 例20.10 の三辺の向きに沿う和。 -/
def sum3 : (fine.E → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj (R := ℚ) (φ := fun _ => ℚ) (side 0) +
    LinearMap.proj (R := ℚ) (φ := fun _ => ℚ) (side 1) +
    LinearMap.proj (R := ℚ) (φ := fun _ => ℚ) (side 2)

/-- 例20.10 の三辺の巡回和が消えることは端点差であることに等しい。 -/
theorem sum3_zero (z : fine.E → ℚ) : sum3 z = 0 ↔ ∃ x, fine.d0 ℚ x = z := by
  change z (side 0) + z (side 1) + z (side 2) = 0 ↔ _
  constructor
  · intro h
    let x (v : fine.V) :=
      let i : Fin 3 := v.val
      if i = 0 then 0 else if i = 1 then z (side 0) else z (side 0) + z (side 1)
    refine ⟨x, ?_⟩
    funext e
    obtain ⟨i, rfl⟩ := side_surjective e
    rw [Cells.d0_apply]
    have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases cases3 i with rfl | rfl | rfl
    · exact sub_zero (z (side 0))
    · exact add_sub_cancel_left (z (side 0)) (z (side 1))
    · change 0 - (z (side 0) + z (side 1)) = z (side 2)
      rw [← h, add_sub_cancel_left]
  · rintro ⟨x, rfl⟩
    rw [Cells.d0_apply, Cells.d0_apply, Cells.d0_apply]
    let a := x (fine.s (side 0))
    let b := x (fine.s (side 1))
    let c := x (fine.s (side 2))
    change b - a + (c - b) + (a - c) = 0
    rw [add_comm (b - a), sub_add_sub_cancel, sub_add_sub_cancel, sub_self]

/-- 例20.10 の併合前に H¹ は一次元。巡回和で有理数体と同一視できる。 -/
def finePeriod : Coker fine ≃ₗ[ℚ] ℚ :=
  periodEquiv sum3 sum3_zero (by
    intro q
    refine ⟨fun e => if e.val.val.1 = 0 then q else 0, ?_⟩
    change q + 0 + 0 = q
    rw [add_zero, add_zero])

/-- 例20.10 の二辺の向きに沿う和。 -/
def sum2 : (pair.E → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj (R := ℚ) (φ := fun _ => ℚ) forward +
    LinearMap.proj (R := ℚ) (φ := fun _ => ℚ) backward

/-- 例20.10 の二辺の巡回和が消える場合の端点差表示と逆。 -/
theorem sum2_zero (z : pair.E → ℚ) : sum2 z = 0 ↔ ∃ x, pair.d0 ℚ x = z := by
  change z forward + z backward = 0 ↔ _
  constructor
  · intro h
    let x (v : pair.V) :=
      let i : (merge 2).2.Class := v.val
      if i = (merge 2).2.proj 1 then 0 else z forward
    have hs : x (pair.s forward) = 0 := if_pos rfl
    have ht : x (pair.t forward) = z forward := if_neg (Ne.symm merge_two.2)
    refine ⟨x, ?_⟩
    funext e
    rw [Cells.d0_apply]
    rcases pair_edges e with rfl | rfl
    · rw [hs, ht, sub_zero]
    · change x (pair.s forward) - x (pair.t forward) = z backward
      rw [hs, ht, ← h, add_sub_cancel_left]
  · rintro ⟨x, rfl⟩
    rw [Cells.d0_apply, Cells.d0_apply]
    exact sub_add_sub_cancel _ _ _ |>.trans (sub_self _)

/-- 例20.10 の併合後の H¹ も巡回和により有理数体と線形同値。 -/
def pairPeriod : Coker pair ≃ₗ[ℚ] ℚ :=
  periodEquiv sum2 sum2_zero (by
    intro q
    let z (e : pair.E) := if e = forward then q else 0
    refine ⟨z, ?_⟩
    change z forward + z backward = q
    simp only [z, if_pos rfl, if_neg (Ne.symm forward_ne_backward), add_zero])

/-- 例20.10 の式 (20.4) は巡回和を保つ。縮約された一辺の寄与は零。 -/
theorem period_compare (x : Coker pair) :
    finePeriod (cycle.compareH1 (merge 2) Set.univ x) = pairPeriod x := by
  obtain ⟨z, rfl⟩ := classOf_surjective pair x
  let p := pullEdge (cycle.visibleMap (merge 2) Set.univ) z
  change p (side 0) + p (side 1) + p (side 2) = z forward + z backward
  obtain ⟨h₀, h₁, h₂⟩ := side_images
  simp only [p, pullEdge_apply, h₀, h₁, h₂, Option.map_none, Option.map_some,
    Option.getD_none, Option.getD_some, zero_add]

/-- 例20.10 の 0 と 1 の併合は全支持部分集合で安全。 -/
theorem merge_two_safe : cycle.Safe (merge 2) := by
  intro A
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨a, ha⟩
  · exact cycle.compareH1_empty _
  · have he : A = Set.univ := by
      apply Set.eq_univ_of_forall
      intro b
      obtain ⟨t, rfl⟩ := (merge 2).1.surjective a
      obtain ⟨u, rfl⟩ := (merge 2).1.surjective b
      exact Subsingleton.elim t u ▸ ha
    subst A
    apply (finePeriod.bijective.of_comp_iff' _).mp
    have eq : finePeriod ∘ cycle.compareH1 (merge 2) Set.univ = pairPeriod :=
      funext period_compare
    rw [eq]
    exact pairPeriod.bijective

/-- 例20.10 の全併合では全可視範囲の H¹ が零となり、安全性が破れる。 -/
theorem top_not_safe : ¬ cycle.Safe ⊤ := by
  intro h
  haveI := cycle.h1_top Set.univ
  have hs : Function.Surjective (finePeriod ∘ cycle.compareH1 ⊤ Set.univ) :=
    finePeriod.surjective.comp (h Set.univ).2
  obtain ⟨x, hx⟩ := hs 0
  obtain ⟨y, hy⟩ := hs 1
  exact zero_ne_one (hx.symm.trans ((congrArg _ (Subsingleton.elim x y)).trans hy))

end
end SHIGURE.Coarsening.Triangle
