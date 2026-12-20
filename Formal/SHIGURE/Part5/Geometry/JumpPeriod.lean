import Formal.SHIGURE.Part5.Geometry.JumpSupport
import Formal.SHIGURE.Part5.Geometry.JumpIntegral

/-!
# 例16.11　可視な三角形ごとの一周和

## Implementation notes

定義16.1 の辺関数から、三辺がすべて見えるラベルだけに一周和を記録する。
各ブロックの次数一の次元だけでは、命題16.10 の制限と差に対する座標が定まらない。
そこで領域と交差のどちらにも同じ巡回順を使う。
原始元は三頂点上で求め、可視頂点に制限する。これで孤立した可視頂点も許せる。
-/

open SHIGURE.Diagnostic.Gluing
noncomputable section
universe u v r
namespace SHIGURE.Diagnostic.Jump

variable {T : Type u} {I : Type v} (P : Area Triangle.cells T I) (Λ : Type r) [CommRing Λ]

/-- 例16.11 の面なし三角形では、定義16.1 の任意の係数環で第二微分が消える。 -/
theorem d1_eq_zero : Family.d1 P.cells Λ = 0 := by
  apply LinearMap.ext
  intro z
  funext i f
  exact Empty.elim f.val

/-- 例16.11 の辺関数を、面がないことにより定義16.1 の複体の閉元にする。 -/
def closed (z : Family.C1 P.cells Λ) : LinearMap.ker ((P.complex Λ).d 1 (1+1)).hom :=
  ⟨z, by
    change Family.d1 P.cells Λ z = 0
    rw [d1_eq_zero, LinearMap.zero_apply]⟩

/-- 例16.11 の `closed` は可視辺の値を保つ。 -/
theorem closed_val (z : Family.C1 P.cells Λ) : (closed P Λ z).val = z := rfl

/-- 例16.11 の可視な閉路を、構成16.2a の向きで一周した辺の和。 -/
def period : Family.C1 P.cells Λ →ₗ[Λ] ({i // Full P i} → Λ) where
  toFun z i := ∑ j, z i.val (edge P i.property j)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]

/-- 例16.11 の `period` の座標公式。三辺の可視性はラベルの条件から得る。 -/
theorem period_apply (z : Family.C1 P.cells Λ) (i : {i // Full P i}) :
    period P Λ z i = ∑ j, z i.val (edge P i.property j) := rfl

/-- 例16.11 の各閉路の最初の辺に指定値を置けば、任意の一周和を実現できる。 -/
theorem period_surjective : Function.Surjective (period P Λ) := by
  classical
  intro y
  refine ⟨fun i e => if h : Full P i then
    (if (show Fin 3 from e.val) = 0 then y ⟨i,h⟩ else 0) else 0, ?_⟩
  funext i
  rw [period_apply]
  simp [i.property, edge_val]

/-- 例16.11 の原始元判定。定義16.1 の支持包含で両端が見え、
全辺が見える場合には各頂点をその出辺の始点として読める。 -/
private theorem exists_d0_iff (i : I) (z : (P.cells i).E → Λ) :
    (∃ x, (P.cells i).d0 Λ x = z) ↔
      ∀ h : Full P i, ∑ j, z (edge P h j) = 0 := by
  let p (j : Fin 3) := ∃ t ∈ P.support.e j, t ∈ P.values i
  have eqv := exists_primitive_iff p z
  constructor
  · rintro ⟨x,hx⟩ h
    refine eqv.mp ⟨fun j => x ((P.cells i).s (edge P h j)), ?_⟩ h
    intro e
    rw [← hx, Cells.d0_apply]
    rfl
  · intro hz
    obtain ⟨x,hx⟩ := eqv.mpr hz
    refine ⟨fun v => x v.val, ?_⟩
    funext e
    rw [Cells.d0_apply]
    exact hx e

/-- 例16.11 の一周和の核は定義16.1 の頂点差の像に一致する。
係数環の除算もラベルの列挙も使わず、値ブロック別に原始元を選ぶ。 -/
theorem ker_period : (period P Λ).ker = LinearMap.range (Family.d0 P.cells Λ) := by
  ext z
  rw [LinearMap.mem_ker]
  constructor
  · intro hz
    have h (i : I) : ∃ x, (P.cells i).d0 Λ x = z i :=
      (exists_d0_iff P Λ i (z i)).mpr fun hi => congrFun hz ⟨i,hi⟩
    choose x hx using h
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    funext i
    exact (exists_d0_iff P Λ i.val _).mp ⟨x i.val, rfl⟩ i.property

end SHIGURE.Diagnostic.Jump
