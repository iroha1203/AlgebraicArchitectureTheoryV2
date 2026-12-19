import Formal.SHIGURE.Part5.Diagnostics.DeformSeriesNatural

/-!
# 定理16.22　往復ホモトピーを含む可換性

## Implementation notes

逆向きの操作では二つの往復が交換される。二つの鎖写像に加え、始点と終点での次数を上げる写像も各次数で比較しておく。
-/

universe u v w r
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M K' L' M' : Cells.{u}} {Λ : Type r} [CommRing Λ]

/-- 定理16.22 の両端の比較。包含 i,j は支持部分系の包含を使う。 -/
structure Both.Coherent (a : Both K L Λ) (b : Both K' L' Λ)
    (i : Chain K K' Λ) (j : Chain L L' Λ) : Prop where
  /-- 両鎖写像に対する可換性。 -/
  maps : j.comp a.hom = b.hom.comp i ∧ i.comp a.inv = b.inv.comp j
  /-- 始点の零次のホモトピー。 -/
  l₀ : ∀ x, i.e (a.left.h₀ x) = b.left.h₀ (i.v x)
  /-- 始点の一次のホモトピー。 -/
  l₁ : ∀ x, i.f (a.left.h₁ x) = b.left.h₁ (i.e x)
  /-- 終点の零次のホモトピー。 -/
  r₀ : ∀ x, j.e (a.right.h₀ x) = b.right.h₀ (j.v x)
  /-- 終点の一次のホモトピー。 -/
  r₁ : ∀ x, j.f (a.right.h₁ x) = b.right.h₁ (j.e x)

/-- 定理16.22 の空列の自然性は任意の包含で成立する。 -/
theorem Both.Coherent.ident (i : Chain K K' Λ) :
    (Strong.ident K Λ).both.Coherent (Strong.ident K' Λ).both i i :=
  ⟨⟨rfl,rfl⟩,fun _ => map_zero _,fun _ => map_zero _,fun _ => map_zero _,fun _ => map_zero _⟩

variable {i : Chain K K' Λ} {j : Chain L L' Λ} {a : Both K L Λ} {b : Both K' L' Λ}

/-- 定理16.22 の逆向きでは始点と終点の自然性を交換する。 -/
theorem Both.Coherent.symm (h : a.Coherent b i j) : a.symm.Coherent b.symm j i :=
  ⟨h.maps.symm,h.r₀,h.r₁,h.l₀,h.l₁⟩

/-- 定理16.22 の往復の片側でのみ非零のホモトピーを持つ収縮の自然性。 -/
theorem Strong.coherent {T : Type v} {U : Support K T} {W : Support L T}
    (d : Strong K L Λ) (hd : d.Supported U W) (hu : U.FaceMono) (hw : W.FaceMono)
    {A B : Set T} (h : A ⊆ B) :
    (d.restrict hd hu hw A).both.Coherent (d.restrict hd hu hw B).both
      (Chain.inclusion Λ hu h) (Chain.inclusion Λ hw h) :=
  ⟨d.square hd hu hw h,fun _ => map_zero _,fun _ => map_zero _,
    d.inclusion_restrict_h₀ hd hu hw h,d.inclusion_restrict_h₁ hd hu hw h⟩

end SHIGURE.Diagnostic.Deformation
