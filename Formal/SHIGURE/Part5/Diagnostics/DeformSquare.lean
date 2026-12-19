import Formal.SHIGURE.Part5.Diagnostics.DeformBasic
import Formal.SHIGURE.Part5.Diagnostics.DeformNatural

/-!
# 定理16.22　鎖写像の包含に対する可換性

## Implementation notes

三つの次数別の等式を鎖写像の等式にまとめる。基本変形を合成した後でも、結合律で一歩ごとの自然性に戻せる。
-/

universe u r v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M : Cells.{u}} {Λ : Type r} [CommRing Λ]

/-- 定理16.22 の鎖写像の外延性。各次数で同じ作用をすればよい。 -/
theorem Chain.ext_maps {a b : Chain K L Λ}
    (v : ∀ x, a.v x = b.v x) (e : ∀ x, a.e x = b.e x) (f : ∀ x, a.f x = b.f x) :
    a = b := by
  cases a
  cases b
  congr 1 <;> apply LinearMap.ext <;> assumption

/-- 定理16.22 の包含と合成の計算に使う鎖写像の結合律。 -/
theorem Chain.assoc {N : Cells.{u}} (a : Chain K L Λ) (b : Chain L M Λ)
    (c : Chain M N Λ) : (c.comp b).comp a = c.comp (b.comp a) := rfl

variable {T : Type v} {U : Support K T} {W : Support L T} {A B : Set T}

/-- 定理16.22 の支持を保つ鎖写像は制限の包含と可換。 -/
theorem Chain.square (a : Chain K L Λ) (ha : a.Supported U W)
    (hu : U.FaceMono) (hw : W.FaceMono) (h : A ⊆ B) :
    (inclusion Λ hw h).comp (a.restrict ha hu hw A) =
      (a.restrict ha hu hw B).comp (inclusion Λ hu h) :=
  ext_maps (a.inclusion_restrict_v ha hu hw h) (a.inclusion_restrict_e ha hu hw h)
    (a.inclusion_restrict_f ha hu hw h)

/-- 定理16.22 の強変形収縮の両方向の自然性。支持の包含は同じ h を使う。 -/
theorem Strong.square (d : Strong K L Λ) (hd : d.Supported U W)
    (hu : U.FaceMono) (hw : W.FaceMono) (h : A ⊆ B) :
    (Chain.inclusion Λ hw h).comp (d.restrict hd hu hw A).both.hom =
      (d.restrict hd hu hw B).both.hom.comp (Chain.inclusion Λ hu h) ∧
    (Chain.inclusion Λ hu h).comp (d.restrict hd hu hw A).both.inv =
      (d.restrict hd hu hw B).both.inv.comp (Chain.inclusion Λ hw h) :=
  ⟨d.s.square hd.s hu hw h,d.r.square hd.r hw hu h⟩

/-- 定理16.22 の基本変形の包含自然性。逆向きの場合は二つの等式を入れ替える。 -/
theorem Basic.square (d : Basic.{u,v,w} U W) (Λ : Type r) [CommRing Λ]
    (hu : U.FaceMono) (h : A ⊆ B) :
    (Chain.inclusion Λ (d.mono hu) h).comp (d.both Λ hu A).hom =
      (d.both Λ hu B).hom.comp (Chain.inclusion Λ hu h) ∧
    (Chain.inclusion Λ hu h).comp (d.both Λ hu A).inv =
      (d.both Λ hu B).inv.comp (Chain.inclusion Λ (d.mono hu) h) := by
  cases d with
  | add U e =>
    exact (Addition.strong e Λ).square (Addition.strong_supported e Λ U) hu
      (Addition.mono e U hu) h
  | remove p =>
    exact ((p.strong Λ).square (p.strong_supported Λ) (p.old_mono hu) hu h).symm
  | divide U e =>
    exact (Division.strong e Λ).square (Division.strong_supported e Λ U hu) hu
      (Division.mono e U hu) h
  | join p =>
    exact ((p.strong Λ).square (p.strong_supported Λ hu) (p.old_mono hu) hu h).symm
  | names m => exact (m.strong Λ).square (m.strong_supported Λ) hu (m.mono hu) h

end SHIGURE.Diagnostic.Deformation
