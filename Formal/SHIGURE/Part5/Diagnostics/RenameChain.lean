import Formal.SHIGURE.Part5.Diagnostics.DeformSupport
import Formal.SHIGURE.Part5.Diagnostics.DeformRename

/-!
# 定理16.22　再展開したセル系から元の名前への鎖同型

## Implementation notes

§16.8 の逆縮約では再展開後の各セルに入力表の名前を付ける。セルの次数別の
全単射を `Finsupp.domLCongr` で自由加群の線形同型に延長する。逆向きも含めて
基底上の作用を残すことで、同型の存在だけからは読めない支持包含を検証できる。
両合成が厳密に恒等なので、式(16.22a)の合成には零ホモトピーを使う。
`simps` の生成補題は付け替えの収縮を両方向の鎖写像と零写像に戻す向きにだけ簡約し、定義全体の展開を避ける。
-/

open Finsupp (single domLCongr_single)
universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation.Rename

variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}
  (m : Rename U W) (Λ : Type w) [CommRing Λ]

/-- 定理16.22 の逆縮約で得る名前の対応を任意の可換係数環上の鎖写像に延長する。
二つの可換式には `Rename` の端点と順序付き三辺の保存を使う。 -/
def chain : Chain K L Λ where
  v := (Finsupp.domLCongr m.v).toLinearMap
  e := (Finsupp.domLCongr m.e).toLinearMap
  f := (Finsupp.domLCongr m.f).toLinearMap
  comm₁ := on_basis ((L.boundary1 Λ).comp (Finsupp.domLCongr m.e).toLinearMap)
    ((Finsupp.domLCongr m.v).toLinearMap.comp (K.boundary1 Λ)) fun a => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, domLCongr_single,
        Cells.boundary1_single, map_sub, m.src, m.tgt]
  comm₂ := on_basis ((L.boundary2 Λ).comp (Finsupp.domLCongr m.f).toLinearMap)
    ((Finsupp.domLCongr m.e).toLinearMap.comp (K.boundary2 Λ)) fun g => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, domLCongr_single,
        Cells.boundary2_single, map_add, map_sub, m.first, m.middle, m.last]

/-- 定理16.22 の `chain` の頂点公式。名前の全単射に沿って係数を保つ。 -/
theorem chain_v (x : K.V) (a : Λ) :
    (m.chain Λ).v (single x a) = single (m.v x) a :=
  domLCongr_single (R := Λ) m.v x a

/-- 定理16.22 の `chain` の辺公式。ループにも同じ全単射を用いる。 -/
theorem chain_e (x : K.E) (a : Λ) :
    (m.chain Λ).e (single x a) = single (m.e x) a :=
  domLCongr_single (R := Λ) m.e x a

/-- 定理16.22 の `chain` の面公式。三辺が一致する別名の面も全単射が区別する。 -/
theorem chain_f (x : K.F) (a : Λ) :
    (m.chain Λ).f (single x a) = single (m.f x) a :=
  domLCongr_single (R := Λ) m.f x a

/-- 定理16.22 の `chain` の頂点での逆公式。頂点の全単射から従う。 -/
theorem symm_chain_v (x : K.V →₀ Λ) :
    (m.symm.chain Λ).v ((m.chain Λ).v x) = x :=
  (Finsupp.domLCongr (R := Λ) m.v).symm_apply_apply x

/-- 定理16.22 の `chain` の辺での逆公式。辺の全単射から従う。 -/
theorem symm_chain_e (x : K.E →₀ Λ) :
    (m.symm.chain Λ).e ((m.chain Λ).e x) = x :=
  (Finsupp.domLCongr (R := Λ) m.e).symm_apply_apply x

/-- 定理16.22 の `chain` の面での逆公式。面の全単射から従う。 -/
theorem symm_chain_f (x : K.F →₀ Λ) :
    (m.symm.chain Λ).f ((m.chain Λ).f x) = x :=
  (Finsupp.domLCongr (R := Λ) m.f).symm_apply_apply x

/-- 定理16.22 の逆縮約に使う式(16.22a)。任意の可換係数環で `Rename` の
逆全単射が鎖写像の両側逆を与え、ホモトピーは両次数で零になる。 -/
@[simps r s h₀ h₁]
def strong : Strong K L Λ where
  r := m.symm.chain Λ
  s := m.chain Λ
  h₀ := 0
  h₁ := 0
  rs₀ := m.symm_chain_v Λ
  rs₁ := m.symm_chain_e Λ
  rs₂ := m.symm_chain_f Λ
  hom₀ x := (congrArg (x - ·) (m.symm.symm_chain_v Λ x)).trans (by
    rw [sub_self, LinearMap.zero_apply, map_zero])
  hom₁ x := (congrArg (x - ·) (m.symm.symm_chain_e Λ x)).trans (by
    rw [sub_self, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, add_zero])
  hom₂ x := (congrArg (x - ·) (m.symm.symm_chain_f Λ x)).trans (sub_self x)

/-- 定理16.22 の `chain` の支持条件。`Rename` の三つの支持等式を基底公式に適用する。 -/
theorem chain_supported : (m.chain Λ).Supported U W where
  v := keeps_of_single _ _ _ m.v (fun x => m.chain_v Λ x 1) (fun x => (m.vertex x).subset)
  e := keeps_of_single _ _ _ m.e (fun x => m.chain_e Λ x 1) (fun x => (m.edge x).subset)
  f := keeps_of_single _ _ _ m.f (fun x => m.chain_f Λ x 1) (fun x => (m.face x).subset)

/-- 定理16.22 の逆縮約での支持保存。名前の対応とその逆の支持等式から、
任意の可換係数環で式(16.22a)の各写像を支持部分集合に制限できる。 -/
theorem strong_supported : (m.strong Λ).Supported U W where
  r := m.symm.chain_supported Λ
  s := m.chain_supported Λ
  h₀ := fun _ _ h => (h rfl).elim
  h₁ := fun _ _ h => (h rfl).elim

end SHIGURE.Diagnostic.Deformation.Rename
