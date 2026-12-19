import Formal.SHIGURE.Part5.Diagnostics.DeformStage
import Formal.SHIGURE.Part5.Diagnostics.DeformBothComp
import Formal.SHIGURE.Part5.Diagnostics.DeformBothDual

/-!
# 定理16.22　十分な細分と基本変形の混合列

## Implementation notes

有限列の中間点を Stage で結び、任意の十分な細分を基本変形の前後に置けるようにする。向きを逆にたどっても同じ支持を比較できるよう細分の逆向きも持たせる。
-/

universe u v w r s t j
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {S I : Type s} {V : I → Type t} {D : ReadingData.{s,t,j} S I V}
  {K L : Cells.{u}} {T : Type v}
variable {p q z : Stage.{u,v,s,t,j} D}

/-- 定理16.22 の有限列。前後の比較先は操作と reading の指定から決まる。 -/
inductive Route : Stage.{u,v,s,t,j} D → Stage.{u,v,s,t,j} D →
    Type (max (u+1) (v+1) (w+1) s t j) where
  /-- 空の列。 -/
  | nil (p : Stage.{u,v,s,t,j} D) : Route p p
  /-- 基本変形を列の先頭に置く。 -/
  | move {p z : Stage.{u,v,s,t,j} D} {L : Cells.{u}} {W : Support L p.T}
      (d : Basic.{u,v,w} p.P.support W) (tail : Route (p.move d) z) : Route p z
  /-- 十分な細分を先頭に置く。 -/
  | refine {p z : Stage.{u,v,s,t,j} D} {F : Type v} (q : S → F)
      (h : Function.Surjective q) (ρ : F → p.T) (e : p.P.q = ρ ∘ q)
      (tail : Route (p.finer q h ρ e) z) : Route p z
  /-- 厳密な逆像になっている細分を逆にたどる。 -/
  | back {p z : Stage.{u,v,s,t,j} D} {F : Type v} (q : S → F)
      (h : Function.Surjective q) (ρ : F → p.T) (e : p.P.q = ρ ∘ q)
      (tail : Route p z) : Route (p.finer q h ρ e) z

variable (Λ : Type r) [CommRing Λ]

/-- 定理16.22 の基本変形で各 Law 値を制限しても同じ式を使える。 -/
def Stage.moveBoth (p : Stage.{u,v,s,t,j} D) {L : Cells.{u}} {W : Support L p.T}
    (d : Basic.{u,v,w} p.P.support W) (a : Option (Label D.value)) :
    Both (p.selected a) ((p.move d).selected a) Λ :=
  (p.selected_move d a).symm ▸ d.both Λ p.P.mono (p.region a)

/-- 定理16.22 の細分で各 Law 値を選んだ後も同じ名前の全単射を用いる。 -/
def Stage.finerBoth (p : Stage.{u,v,s,t,j} D) {F : Type v} (q : S → F)
    (h : Function.Surjective q) (ρ : F → p.T) (e : p.P.q = ρ ∘ q)
    (a : Option (Label D.value)) :
    Both (p.selected a) ((p.finer q h ρ e).selected a) Λ :=
  (p.selected_finer q h ρ e a).symm ▸
    ((inverseNames p.P.mono (coarsen_surjective p.P.surj e) (p.region a)).strong Λ).both

/-- 定理16.22 の任意の混合列の鎖ホモトピー同値。各段階で同じ Law 値を選択する。 -/
def Route.both (d : Route.{u,v,w,s,t,j} p z) (a : Option (Label D.value)) :
    Both (p.selected a) (z.selected a) Λ := by
  induction d with
  | nil p => exact (Strong.ident _ Λ).both
  | move d _ ih => exact (Stage.moveBoth Λ _ d a).trans ih
  | refine q h ρ e _ ih => exact (Stage.finerBoth Λ _ q h ρ e a).trans ih
  | back q h ρ e _ ih => exact (Stage.finerBoth Λ _ q h ρ e a).symm.trans ih

/-- 定理16.22 の混合列は支持領域の非空性を保ち反映する。 -/
theorem Route.nonempty_iff (d : Route.{u,v,w,s,t,j} p z) : p.A.Nonempty ↔ z.A.Nonempty := by
  have pre {F T : Type v} {ρ : F → T} (h : Function.Surjective ρ) (A : Set T) :
      A.Nonempty ↔ (ρ ⁻¹' A).Nonempty :=
    ⟨fun ⟨x,hx⟩ => by obtain ⟨y,rfl⟩ := h x; exact ⟨y,hx⟩,
      fun ⟨y,hy⟩ => ⟨ρ y,hy⟩⟩
  induction d with
  | nil => rfl
  | move _ _ ih => exact ih
  | @refine p _ _ q h ρ e _ ih => exact (pre (coarsen_surjective p.P.surj e) p.A).trans ih
  | @back p _ _ q h ρ e _ ih => exact (pre (coarsen_surjective p.P.surj e) p.A).symm.trans ih

end SHIGURE.Diagnostic.Deformation
