import Formal.SHIGURE.Part5.Diagnostics.DeformCoherent
import Formal.SHIGURE.Part5.Diagnostics.DeformInverseSquare

/-!
# 定理16.22　基本変形と reading の細分における往復ホモトピーの自然性

## Implementation notes

式(16.22a) のホモトピーは逆操作で始点側に移る。復元したセル系の収縮に
`Strong.coherent` を適用してから両端を交換すると、合成の際にも同じ
ホモトピーを比較できる。細分の同型では両方の往復が恒等なので両端で零を使う。
-/

universe u v w r
noncomputable section
namespace SHIGURE.Diagnostic.Deformation

variable {K L : Cells.{u}} {T : Type v} {F : Type w} {U : Support K T}
  {W : Support L T} {A B : Set T}

/-- 定理16.22 の有限合成に用いる基本変形一歩の自然性。定義16.1 の face 単調性と
定理16.22 の可換係数環および支持包含のもと、各操作の支持保存から両鎖写像と
両端の往復ホモトピーが包含と可換になる。 -/
theorem Basic.coherent (d : Basic.{u,v,w} U W) (Λ : Type r) [CommRing Λ]
    (hu : U.FaceMono) (h : A ⊆ B) :
    (d.both Λ hu A).Coherent (d.both Λ hu B)
      (Chain.inclusion Λ hu h) (Chain.inclusion Λ (d.mono hu) h) := by
  cases d with
  | add U e =>
    exact (Addition.strong e Λ).coherent (Addition.strong_supported e Λ U) hu
      (Addition.mono e U hu) h
  | remove p =>
    exact ((p.strong Λ).coherent (p.strong_supported Λ) (p.old_mono hu) hu h).symm
  | divide U e =>
    exact (Division.strong e Λ).coherent (Division.strong_supported e Λ U hu) hu
      (Division.mono e U hu) h
  | join p =>
    exact ((p.strong Λ).coherent (p.strong_supported Λ hu) (p.old_mono hu) hu h).symm
  | names m => exact (m.strong Λ).coherent (m.strong_supported Λ) hu (m.mono hu) h

/-- 定理16.22 の有限合成に用いる細分一歩の自然性。定義16.1 の face 単調性と
定理16.22 の可換係数環、reading の全射、支持包含から `inverse_square` で両鎖写像を
比較する。細かい側の包含は逆像の単調性から従い、両端の零ホモトピーとも可換になる。 -/
theorem inverse_coherent (Λ : Type r) [CommRing Λ] (hu : U.FaceMono)
    {ρ : F → T} (h : Function.Surjective ρ) {A B : Set T} (inc : A ⊆ B) :
    ((inverseNames hu h A).strong Λ).both.Coherent ((inverseNames hu h B).strong Λ).both
      (Chain.inclusion Λ hu inc)
      (Chain.inclusion Λ (inverse_mono hu ρ) (Set.preimage_mono inc)) :=
  ⟨inverse_square Λ hu h inc, fun _ => map_zero _, fun _ => map_zero _,
    fun _ => map_zero _, fun _ => map_zero _⟩

end SHIGURE.Diagnostic.Deformation
