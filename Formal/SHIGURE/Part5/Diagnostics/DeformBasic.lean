import Formal.SHIGURE.Part5.Diagnostics.AddApplication
import Formal.SHIGURE.Part5.Diagnostics.DivideApplication
import Formal.SHIGURE.Part5.Diagnostics.DeformBoth

/-!
# 定理16.22　支持付き基本変形の一歩

## Implementation notes

各操作の出力を添字に置き、収縮や支持条件を追加の入力にしない。逆パターンの出現添字はセル名と別の宇宙でよい。再展開による名前の違いを、支持と接続を保つ付け替えで吸収する。
-/

universe u v w r
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M : Cells.{u}} {T : Type v}
  {U : Support K T} {W : Support L T} {X : Support M T}

/-- 定理16.22 の四操作とセル名の付け替え。列に用いる入力の有限性は定義16.1 から。 -/
inductive Basic {T : Type v} : {K L : Cells.{u}} → Support K T → Support L T →
    Type (max (u+1) v (w+1)) where
  /-- 指定した辺への三角形追加。 -/
  | add {K : Cells.{u}} (U : Support K T) (e : K.E) : Basic U (Addition.support e U)
  /-- 指定した逆パターンでの三角形削除。 -/
  | remove {L : Cells.{u}} {W : Support L T} (p : Addition.Pattern W) : Basic W p.oldSupport
  /-- 指定した辺の分割と全出現の再三角形化。 -/
  | divide {K : Cells.{u}} (U : Support K T) (e : K.E) : Basic U (Division.support e U)
  /-- 指定した全接続からの辺の復元。 -/
  | join {L : Cells.{u}} {W : Support L T} {O : Type w} (p : Division.Pattern W O) :
      Basic W p.oldSupport
  /-- セル名の全単射による同一視。 -/
  | names {K L : Cells.{u}} {U : Support K T} {W : Support L T} (m : Rename U W) : Basic U W

/-- 定理16.22 の付け替えは端点と三辺と支持を保つため face 単調性を移す。 -/
theorem Rename.mono (m : Rename U W) (hu : U.FaceMono) : W.FaceMono where
  src x := by
    obtain ⟨a,rfl⟩ := m.e.surjective x
    rw [← m.edge,← m.src,← m.vertex]
    exact hu.src a
  tgt x := by
    obtain ⟨a,rfl⟩ := m.e.surjective x
    rw [← m.edge,← m.tgt,← m.vertex]
    exact hu.tgt a
  first x := by
    obtain ⟨g,rfl⟩ := m.f.surjective x
    rw [← m.face,← m.first,← m.edge]
    exact hu.first g
  middle x := by
    obtain ⟨g,rfl⟩ := m.f.surjective x
    rw [← m.face,← m.middle,← m.edge]
    exact hu.middle g
  last x := by
    obtain ⟨g,rfl⟩ := m.f.surjective x
    rw [← m.face,← m.last,← m.edge]
    exact hu.last g

/-- 定理16.22 の基本変形後の単調性は始点側だけから得られる。 -/
theorem Basic.mono (d : Basic.{u,v,w} U W) (hu : U.FaceMono) : W.FaceMono := by
  cases d with
  | add _ e => exact Addition.mono e _ hu
  | remove p => exact p.old_mono hu
  | divide _ e => exact Division.mono e _ hu
  | join p => exact p.old_mono hu
  | names m => exact m.mono hu

/-- 定理16.22 の基本変形。元の支持の単調性から任意の支持で両側の往復を得る。 -/
def Basic.both (d : Basic.{u,v,w} U W) (Λ : Type r) [CommRing Λ]
    (hu : U.FaceMono) (A : Set T) :
    Both (U.visible hu A) (W.visible (d.mono hu) A) Λ := by
  cases d with
  | add _ e => exact (Addition.visible Λ A e hu).both
  | remove p => exact (p.visible Λ A hu).both.symm
  | divide _ e => exact (Division.visible e Λ _ hu A).both
  | join p => exact (p.visible Λ hu A).both.symm
  | names m => exact ((m.strong Λ).restrict (m.strong_supported Λ) hu (m.mono hu) A).both

end SHIGURE.Diagnostic.Deformation
