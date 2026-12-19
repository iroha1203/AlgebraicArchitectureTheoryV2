import Formal.SHIGURE.Part5.Arithmetic.IntegerLoops
import Mathlib.Algebra.Group.Equiv.TypeTags

/-!
# 例16.30　整数座標による核輸送

## Implementation notes

第11章の `Selection.A` をそのまま使い、同型 `entry` で整数座標を与える。
各辺の輸送を符号の表で定義すると、元の操作との整合を別途示す必要がある。
ここでは半直積の積を式 (11.1) に代入し、輸送の一意性から符号を求める。
-/

noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine

/-- 例16.30 の固定平行移動量 `t` に対し、`kernel` を使って頂点の核に整数座標を入れる。 -/
def entry (t : ℤ) (x : Quiver.SingleObj Name) : ℤ ≃+ (choice t).A x :=
  kernel.toAdditiveRight.trans ((choice t).coordinates x).symm

/-- 例16.30 の任意の整数補正 `m` は、`entry` を通じて元の塔で平行移動として作用する。 -/
theorem act_entry (t : ℤ) (x : Quiver.SingleObj Name) (m : ℤ) :
    (choice t).act (entry t x m) = affine m 1 := rfl

/-- 例16.30 の半直積で、任意の操作と平行移動について式 (11.1) を計算する。 -/
private theorem move (g : Aff) (m : ℤ) :
    affine ((g.right : ℤ) * m) 1 * g = g * affine m 1 := by
  obtain ⟨v, s⟩ := g
  change affine ((s : ℤ) * m) 1 * affine v.toAdd s = affine v.toAdd s * affine m 1
  rw [affine_mul, affine_mul, Units.val_one, one_mul, one_mul, mul_one, add_comm]

/-- 例16.30 の各ループの輸送を、基準操作 `choice_base` と式 (11.1) の一意性から求める。 -/
theorem edgeRho_entry (t : ℤ) (d : Edge (Quiver.SingleObj Name)) (m : ℤ) :
    (choice t).edgeRho d (entry t d.1 m) = entry t d.2.1 (((ops t d).right : ℤ) * m) := by
  obtain ⟨x, y, edge⟩ := d
  symm
  apply (choice t).rho_unique edge.toPath (entry t x m)
  rw [Selection.path_edge, choice_base, act_entry, act_entry]
  exact move _ _

/-- 例16.30 で設定11.1 が求める輸送の全単射性は、線形成分が整数の単元であることから従う。 -/
theorem edge_bijective (t : ℤ) (d : Edge (Quiver.SingleObj Name)) :
    Function.Bijective ((choice t).edgeRho d) := by
  have h : ⇑((choice t).edgeRho d) =
      (entry t d.2.1) ∘ AddAut.mulLeft (ops t d).right ∘ (entry t d.1).symm := by
    funext b
    obtain ⟨m, rfl⟩ := (entry t d.1).surjective b
    rw [edgeRho_entry, Function.comp_apply, Function.comp_apply, AddEquiv.symm_apply_apply]
    rfl
  rw [h]
  exact (entry t d.2.1).bijective.comp
    ((AddAut.mulLeft (ops t d).right).bijective.comp (entry t d.1).symm.bijective)

end SHIGURE.Ariadne.IntegerAffine
