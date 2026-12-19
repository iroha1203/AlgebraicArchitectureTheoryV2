import Formal.SHIGURE.Part5.Diagnostics.DeformNested

/-!
# 定理16.22　各 Law 成分の支持包含

## Implementation notes

ラベルへの制限は領域との交差なので、細分の前後で二つの交差をそれぞれ逆像に取り替える。置き換えの等式を集合の段階で消去し、鎖の各次数での型変換を避ける。
-/

universe u v w r s t j
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {S I : Type s} {V : I → Type t} {D : ReadingData.{s,t,j} S I V}
  {K L : Cells.{u}} {T : Type v}
variable {p q z : Stage.{u,v,s,t,j} D}

variable (Λ : Type r) [CommRing Λ]

/-- 定理16.22 の対応する二領域で、同じ Law 値への制限は包含を保つ。 -/
theorem Stage.region_mono (B : Upper p) (a : Option (Label D.value)) :
    p.region a ⊆ (p.widen B).region a := by
  cases a with
  | none => exact B.property
  | some _ => exact fun _ h => ⟨h.1,B.property h.2⟩

/-- 定理16.22 の同じ成分における包含鎖写像。 -/
def Stage.inc (p : Stage.{u,v,s,t,j} D) (B : Upper p) (a : Option (Label D.value)) :
    Chain (p.selected a) ((p.widen B).selected a) Λ :=
  Chain.inclusion Λ p.P.mono (Stage.region_mono B a)

/-- 定理16.22 で成分を選んだ後の基本変形の両方向とホモトピーの自然性。 -/
theorem Stage.move_coherent (p : Stage.{u,v,s,t,j} D) {W : Support L p.T}
    (d : Basic.{u,v,w} p.P.support W) (B : Upper p) (a : Option (Label D.value)) :
    (p.moveBoth Λ d a).Coherent ((p.widen B).moveBoth Λ d a)
      (p.inc Λ B a) ((p.move d).inc Λ B a) := by
  cases a <;> exact d.coherent Λ p.P.mono (Stage.region_mono B _)

/-- 定理16.22 の細分の可換性を、逆像に等しい二領域へ移す。 -/
private theorem change_preimage {F : Type v} {U : Support K T}
    (hu : U.FaceMono) {ρ : F → T} (h : Function.Surjective ρ)
    {A B : Set T} (inc : A ⊆ B) {A' B' : Set F} (inc' : A' ⊆ B')
    (e : A' = ρ ⁻¹' A) (f : B' = ρ ⁻¹' B) :
    let V := inverseSupport U ρ
    let g : Both (U.visible hu A) (V.visible (inverse_mono hu ρ) A') Λ :=
      (congrArg (V.visible (inverse_mono hu ρ)) e).symm ▸ ((inverseNames hu h A).strong Λ).both
    let k : Both (U.visible hu B) (V.visible (inverse_mono hu ρ) B') Λ :=
      (congrArg (V.visible (inverse_mono hu ρ)) f).symm ▸ ((inverseNames hu h B).strong Λ).both
    g.Coherent k (Chain.inclusion Λ hu inc) (Chain.inclusion Λ (inverse_mono hu ρ) inc') := by
  subst A' B'
  exact inverse_coherent Λ hu h inc

/-- 定理16.22 の降下式による、成分を選んだ後の細分の支持領域の一致。 -/
theorem Stage.region_finer (p : Stage.{u,v,s,t,j} D) {F : Type v}
    (q : S → F) (h : Function.Surjective q) (ρ : F → p.T) (e : p.P.q = ρ ∘ q)
    (a : Option (Label D.value)) :
    (p.finer q h ρ e).region a = ρ ⁻¹' p.region a := by
  cases a with
  | none => rfl
  | some a => exact (preimage_labelSet_inter D.value h p.P.surj p.P.sufficient e a p.A).symm

/-- 定理16.22 の細分の自然性。両領域に同じ十分な reading の分解式を使う。 -/
theorem Stage.finer_coherent (p : Stage.{u,v,s,t,j} D) {F : Type v}
    (q : S → F) (h : Function.Surjective q) (ρ : F → p.T) (e : p.P.q = ρ ∘ q)
    (B : Upper p) (a : Option (Label D.value)) :
    (p.finerBoth Λ q h ρ e a).Coherent ((p.widen B).finerBoth Λ q h ρ e a)
      (p.inc Λ B a) ((p.finer q h ρ e).inc Λ (p.upstairs q h ρ e B) a) :=
  change_preimage Λ p.P.mono (coarsen_surjective p.P.surj e)
    (Stage.region_mono B a) (Stage.region_mono (p.upstairs q h ρ e B) a)
    (p.region_finer q h ρ e a) ((p.widen B).region_finer q h ρ e a)

end SHIGURE.Diagnostic.Deformation
