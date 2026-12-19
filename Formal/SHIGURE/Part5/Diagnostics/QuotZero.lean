import Formal.SHIGURE.Part5.Diagnostics.QuotMap

/-!
# 定理16.6　退化部分への制限の零次の核

## Implementation notes

零次の退化部分は退化辺の端点差で生成される。端点差は一次独立とは限らないので、
`A` の像への全射に沿って引き戻し、退化辺の自由加群の基底で評価する。
各 Φ の頂点関数は `onComponent` で成分に降ろすため、代表頂点の選択を要しない。
-/

open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の `ρ₀` の評価補題。§16.3 の退化辺に定義16.1 の向きで端点差を取る。 -/
theorem ρ₀_A_single (z : K.V → ℚ) (a : VerticalEdge m) :
    ρ₀ m z ((A m).rangeRestrict (single a 1)) = z (K.t a.val) - z (K.s a.val) := by
  rw [restrictDual_apply, i₀_apply]
  change llift ℚ ℚ ℚ K.V z (A m (single a 1)) = _
  rw [A_single, map_sub]
  simp

/-- 定理16.6 の証明第1段階の零次の核の判定。§16.3 の細頂点上の任意の有理関数に対し、
退化辺の両端での一致だけで制限の消滅を判定できる。 -/
theorem ρ₀_eq_zero_iff (z : K.V → ℚ) :
    ρ₀ m z = 0 ↔ ∀ a : VerticalEdge m, z (K.s a.val) = z (K.t a.val) := by
  constructor
  · intro h a
    apply Eq.symm
    rw [← sub_eq_zero, ← ρ₀_A_single m z a, h, LinearMap.zero_apply]
  · intro h
    have vanishes : (ρ₀ m z).comp (A m).rangeRestrict = 0 := by
      apply (llift ℚ ℚ ℚ (VerticalEdge m)).symm.injective
      funext a
      rw [llift_symm_apply, llift_symm_apply, LinearMap.comp_apply, ρ₀_A_single,
        LinearMap.zero_apply, h a, sub_self]
    apply LinearMap.ext
    rintro ⟨_, x, rfl⟩
    exact LinearMap.congr_fun vanishes x

/-- 定理16.6 の短完全列の零次の中央での完全性。命題16.2 の整合性のもとで
構成16.5 の Φ の各連結成分に降りる関数がちょうど制限の核をなす。 -/
theorem zero_preimage (z : K.V → ℚ) :
    ρ₀ m z = 0 ↔ ∃ y : Verts m hm → ℚ, (eps m hm).f 0 y = z := by
  rw [ρ₀_eq_zero_iff]
  constructor
  · intro h
    let y : Verts m hm → ℚ := fun v =>
      onComponent (phi m hm v.1) (fun x => z x.val)
        (fun a => h ⟨a.val, a.property.1⟩) v.2
    refine ⟨y, ?_⟩
    funext v
    rw [eps_zero]
    rfl
  · rintro ⟨y, rfl⟩ a
    rw [eps_zero, eps_zero, mark_collapse m hm a.val a.property]

end SHIGURE.Diagnostic.Image
