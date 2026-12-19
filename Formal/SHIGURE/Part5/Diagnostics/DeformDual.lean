import Formal.SHIGURE.Part5.Diagnostics.DeformChain
import Formal.SHIGURE.Part5.Diagnostics.CellComplex
import Formal.SHIGURE.Part5.Diagnostics.ThreeMap

/-!
# 定理16.22　強変形収縮の双対

## Implementation notes

定義16.1 の関数加群上の双対化 `Cells.pull` を用い、鎖写像の二つの可換式から
`Three.map` で全整数次数の射を作る。辺分割では一辺が二辺の和に移るので、
セル名の写像による引き戻しでは表せない。式(16.22a)の和と差も同じ双対化で移し、
ホモトピーの各成分を定義16.1 の二つの微分で記述する。
-/

open CategoryTheory Finsupp

universe u w

noncomputable section

namespace SHIGURE.Diagnostic.Deformation

variable {K L : Cells.{u}} {Λ : Type w} [CommRing Λ]

/-- 定理16.22 の鎖写像を定義16.1 の双対微分に渡す。端点差との可換式。 -/
theorem Chain.pull_comm₁ (a : Chain K L Λ) :
    (K.d0 Λ).comp (Cells.pull a.v) = (Cells.pull a.e).comp (L.d0 Λ) := by
  change (Cells.pull (K.boundary1 Λ)).comp _ = (Cells.pull a.e).comp (Cells.pull (L.boundary1 Λ))
  rw [← Cells.pull_comp,← Cells.pull_comp]
  exact congrArg Cells.pull (LinearMap.ext fun x => (a.comm₁ x).symm)

/-- 定理16.22 の鎖写像条件のうち三辺との可換式から得る `Chain.pull` の第二正方形。 -/
theorem Chain.pull_comm₂ (a : Chain K L Λ) :
    (K.d1 Λ).comp (Cells.pull a.e) = (Cells.pull a.f).comp (L.d1 Λ) := by
  change (Cells.pull (K.boundary2 Λ)).comp _ = (Cells.pull a.f).comp (Cells.pull (L.boundary2 Λ))
  rw [← Cells.pull_comp, ← Cells.pull_comp]
  exact congrArg Cells.pull (LinearMap.ext fun x => (a.comm₂ x).symm)

/-- 定理16.22 の任意の鎖写像を、定義16.1 のコチェイン複体の射に双対化する。 -/
def Chain.pull (a : Chain K L Λ) : L.cochains Λ ⟶ K.cochains Λ :=
  Three.map (A := L.short Λ) (B := K.short Λ)
    { τ₁ := ModuleCat.ofHom (Cells.pull a.v)
      τ₂ := ModuleCat.ofHom (Cells.pull a.e)
      τ₃ := ModuleCat.ofHom (Cells.pull a.f)
      comm₁₂ := ModuleCat.hom_ext a.pull_comm₁
      comm₂₃ := ModuleCat.hom_ext a.pull_comm₂ }

/-- 定理16.22 の鎖写像の頂点成分から `Chain.pull` の零次を計算する。 -/
theorem Chain.pull_zero (a : Chain K L Λ) :
    a.pull.f 0 = ModuleCat.ofHom (Cells.pull a.v) := rfl

/-- 定理16.22 の鎖写像の辺成分から `Chain.pull` の一次を計算する。 -/
theorem Chain.pull_one (a : Chain K L Λ) :
    a.pull.f 1 = ModuleCat.ofHom (Cells.pull a.e) := rfl

/-- 定理16.22 の鎖写像の面成分から `Chain.pull` の二次を計算する。 -/
theorem Chain.pull_two (a : Chain K L Λ) :
    a.pull.f 2 = ModuleCat.ofHom (Cells.pull a.f) := rfl

variable {X Y : Type u}

/-- 式(16.22a) の各次数の左逆を定義16.1 の関数加群へ移す補題。 -/
private theorem pull_left_inverse (r : (Y →₀ Λ) →ₗ[Λ] (X →₀ Λ))
    (s : (X →₀ Λ) →ₗ[Λ] (Y →₀ Λ)) (h : ∀ x, r (s x) = x) :
    (Cells.pull s).comp (Cells.pull r) = LinearMap.id := by
  have e : r.comp s = LinearMap.id := LinearMap.ext h
  rw [← Cells.pull_comp, e, Cells.pull_id]

/-- 定理16.22 の式(16.22a)の左逆から、旧セル系のコチェイン上の恒等射を得る。 -/
theorem Strong.pull_rs (d : Strong K L Λ) : d.r.pull ≫ d.s.pull = 𝟙 (K.cochains Λ) := by
  apply Three.hom_ext
  · exact ModuleCat.hom_ext (pull_left_inverse d.r.v d.s.v d.rs₀)
  · exact ModuleCat.hom_ext (pull_left_inverse d.r.e d.s.e d.rs₁)
  · exact ModuleCat.hom_ext (pull_left_inverse d.r.f d.s.f d.rs₂)

/-- 式(16.22a) の左辺の双対化に使う、定義16.1 の基底評価による差の公式。 -/
private theorem pull_sub (a b : (X →₀ Λ) →ₗ[Λ] (X →₀ Λ)) :
    Cells.pull (a - b) = Cells.pull a - Cells.pull b := by
  apply LinearMap.ext
  intro x
  funext i
  rw [Cells.pull_apply, LinearMap.sub_apply, map_sub]
  rfl

/-- 式(16.22a) の一次の右辺の双対化に使う、定義16.1 の基底評価による和の公式。 -/
private theorem pull_add (a b : (X →₀ Λ) →ₗ[Λ] (X →₀ Λ)) :
    Cells.pull (a + b) = Cells.pull a + Cells.pull b := by
  apply LinearMap.ext
  intro x
  funext i
  rw [Cells.pull_apply, LinearMap.add_apply, map_add]
  rfl

/-- 定理16.22 の式(16.22a)の頂点での等式から得る、双対ホモトピーの零次の式。 -/
theorem Strong.pull_hom₀ (d : Strong K L Λ) :
    LinearMap.id - (Cells.pull d.r.v).comp (Cells.pull d.s.v) =
      (Cells.pull d.h₀).comp (L.d0 Λ) := by
  have e : LinearMap.id - d.s.v.comp d.r.v = (L.boundary1 Λ).comp d.h₀ :=
    LinearMap.ext d.hom₀
  have h := congrArg Cells.pull e
  rw [pull_sub, Cells.pull_id, Cells.pull_comp, Cells.pull_comp] at h
  exact h

/-- 定理16.22 の式(16.22a)の辺での等式から得る、双対ホモトピーの一次の式。 -/
theorem Strong.pull_hom₁ (d : Strong K L Λ) :
    LinearMap.id - (Cells.pull d.r.e).comp (Cells.pull d.s.e) =
      (Cells.pull d.h₁).comp (L.d1 Λ) + (L.d0 Λ).comp (Cells.pull d.h₀) := by
  have e : LinearMap.id - d.s.e.comp d.r.e =
      (L.boundary2 Λ).comp d.h₁ + d.h₀.comp (L.boundary1 Λ) :=
    LinearMap.ext d.hom₁
  have h := congrArg Cells.pull e
  rw [pull_sub, Cells.pull_id, pull_add, Cells.pull_comp, Cells.pull_comp, Cells.pull_comp] at h
  exact h

/-- 定理16.22 の式(16.22a)の面での等式から得る、双対ホモトピーの二次の式。 -/
theorem Strong.pull_hom₂ (d : Strong K L Λ) :
    LinearMap.id - (Cells.pull d.r.f).comp (Cells.pull d.s.f) =
      (L.d1 Λ).comp (Cells.pull d.h₁) := by
  have e : LinearMap.id - d.s.f.comp d.r.f = d.h₁.comp (L.boundary2 Λ) :=
    LinearMap.ext d.hom₂
  have h := congrArg Cells.pull e
  rw [pull_sub, Cells.pull_id, Cells.pull_comp, Cells.pull_comp] at h
  exact h

end SHIGURE.Diagnostic.Deformation
