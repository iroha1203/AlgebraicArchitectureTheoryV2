import Formal.SHIGURE.Part5.Diagnostics.LocalUp
import Formal.SHIGURE.Part5.Diagnostics.LocalCoker
import Formal.SHIGURE.Part5.Diagnostics.LocalPair
import Formal.SHIGURE.Part5.Diagnostics.QuotMap

/-!
# 定理16.6　適合空間と退化部分の一次コホモロジー

## Implementation notes

退化部分の余核表示と双対性を組み合わせる。各ファイバーのコホモロジーを同じサイクルで評価するので、商の基底や補空間を選ばない。
-/

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の κ の双対を各ファイバーのコホモロジーから読む。 -/
def κDual : U m hm →ₗ[ℚ] Dual ℚ (LinearMap.ker (B m)) :=
  (κ m hm).dualMap.comp (pairingW m hm).toLinearMap

/-- 定理16.6 の適合条件を調べる評価式。 -/
theorem κDual_apply (r : U m hm) (y : LinearMap.ker (B m)) :
    κDual m hm r y = pairingW m hm r (κ m hm y) := rfl

/-- 定理16.6 の適合空間。 -/
abbrev R := LinearMap.ker (κDual m hm)

/-- 定理16.6 の適合条件を混在面の組合せで判定する。 -/
theorem mem_R (r : U m hm) : r ∈ R m hm ↔
    ∀ y : LinearMap.ker (B m), pairingW m hm r (θ m hm (vClass m hm (cycleD m y))) = 0 :=
  ⟨fun h y => LinearMap.congr_fun (LinearMap.mem_ker.mp h) y,fun h => LinearMap.ext h⟩

/-- 定理16.6 で双対の核を像の零化空間に移す一般の同型。 -/
def kernelAnnihilator {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℚ X] [Module ℚ Y] [Module ℚ Z] (k : X →ₗ[ℚ] Y) (e : Z ≃ₗ[ℚ] Dual ℚ Y) :
    LinearMap.ker (k.dualMap.comp e.toLinearMap) ≃ₗ[ℚ] (LinearMap.range k).dualAnnihilator where
  toFun r := ⟨e r.val, (Submodule.mem_dualAnnihilator _).mpr fun _ ⟨y,hy⟩ =>
    hy ▸ LinearMap.congr_fun (LinearMap.mem_ker.mp r.property) y⟩
  invFun f := ⟨e.symm f.val, LinearMap.mem_ker.mpr (LinearMap.ext fun y => by
    change e (e.symm f.val) (k y) = 0
    rw [LinearEquiv.apply_symm_apply]
    exact (Submodule.mem_dualAnnihilator _).mp f.property _ ⟨y,rfl⟩)⟩
  left_inv r := Subtype.ext (e.symm_apply_apply r.val)
  right_inv f := Subtype.ext (e.apply_symm_apply f.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' c x := Subtype.ext (map_smul e c x.val)

/-- 定理16.6 で零化空間へ移しても同じ汎関数を与える。 -/
theorem kernelAnnihilator_apply {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Module ℚ X] [Module ℚ Y] [Module ℚ Z]
    (k : X →ₗ[ℚ] Y) (e : Z ≃ₗ[ℚ] Dual ℚ Y) (r : LinearMap.ker (k.dualMap.comp e.toLinearMap)) :
    (kernelAnnihilator k e r).val = e r.val := rfl

/-- 定理16.6 の適合空間の汎関数は κ の像を消す。 -/
def compatPair : R m hm ≃ₗ[ℚ] (LinearMap.range (κ m hm)).dualAnnihilator :=
  kernelAnnihilator (κ m hm) (pairingW m hm)

/-- 定理16.6 の評価同型の座標。 -/
theorem compatPair_apply (r : R m hm) :
    (compatPair m hm r).val = pairingW m hm r.val := rfl

/-- 定理16.6 の Q の一次コホモロジーを L の一次ホモロジー上で評価する。 -/
def dualL : (Q m hm).homology 1 ≃ₗ[ℚ] Dual ℚ ((L m hm).homology 1) :=
  (upEval _ _ (l₁_l₂ m hm)).trans (equivL m hm).dualMap

/-- 定理16.6 の Q の類の代表は L のサイクルにそのまま作用する。 -/
theorem dualL_class (z : LinearMap.ker (l₂ m).dualMap) (v : LinearMap.ker (l₁ m)) :
    dualL m hm (classOf (Q m hm) 1 z) ((equivL m hm).symm (lClass m hm v)) = z.val v.val := by
  exact (congrArg (upEval _ _ (l₁_l₂ m hm) (classOf (Q m hm) 1 z))
    ((equivL m hm).apply_symm_apply (lClass m hm v))).trans (upEval_class _ _ (l₁_l₂ m hm) z v)

/-- 定理16.6 の H¹(Q) と適合空間 R の自然同型。 -/
def relationEquiv : (Q m hm).homology 1 ≃ₗ[ℚ] R m hm :=
  dualL m hm ≪≫ₗ (cokerEquiv m hm).dualMap ≪≫ₗ
    (LinearMap.range (κ m hm)).dualQuotEquivDualAnnihilator ≪≫ₗ (compatPair m hm).symm

/-- 定理16.6 の自然同型は κ の余核の双対を通じて局所ホモロジーに作用する。 -/
theorem relationEquiv_apply (x : (Q m hm).homology 1) (w : W m hm) :
    pairingW m hm (relationEquiv m hm x).val w = dualL m hm x (fromW m hm w) := by
  rw [← compatPair_apply, relationEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rfl

end SHIGURE.Diagnostic.Image
