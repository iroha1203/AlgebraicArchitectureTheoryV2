import Formal.SHIGURE.Part5.Diagnostics.DeformBasic
import Formal.SHIGURE.Part5.Diagnostics.DeformBothComp
import Formal.SHIGURE.Part5.Diagnostics.DeformBothDual

/-!
# 定理16.22　同じ支持の台集合上の基本変形の有限列

## Implementation notes

§16.8 の逆パターンも含めて、セル系と支持を両端に添字として持たせる。
通常のリストでは隣り合う項の支持の一致を別に証明する必要があり、
命題値の推移閉包では各項の基底式から合成写像を取り出せない。
列を先頭からたどり、始点の face 単調性を次の項に渡してから、
両端の往復に式(16.22a)の合成則を適用する。双対では mathlib の
`HomotopyEquiv.toHomologyIso` で各次数のコホモロジー同型を得る。
-/

open CategoryTheory
universe u v w r
noncomputable section
namespace SHIGURE.Diagnostic.Deformation

/-- 定理16.22 の有限列。定義16.1 の支持を添字に取り、一歩の入力は `Basic` に従う。 -/
inductive Series {T : Type v} : {K L : Cells.{u}} → Support K T → Support L T →
    Type (max (u+1) v (w+1)) where
  /-- 定理16.22 の長さ零の列。任意の支持から始められる。 -/
  | nil {K : Cells.{u}} (U : Support K T) : Series U U
  /-- 定理16.22 の基本変形の出力を残りの列の始点とする。 -/
  | cons {K L M : Cells.{u}} {U : Support K T} {W : Support L T} {X : Support M T}
      (d : Basic.{u,v,w} U W) (s : Series W X) : Series U X

namespace Series

variable {K L M : Cells.{u}} {T : Type v}
  {U : Support K T} {W : Support L T} {X : Support M T}

/-- 定理16.22 の列の API。定義16.1 の始点の face 単調性を `Basic.mono` で終点まで移す。 -/
theorem mono (s : Series.{u,v,w} U W) (hu : U.FaceMono) : W.FaceMono := by
  induction s with
  | nil => exact hu
  | cons d _ ih => exact ih (d.mono hu)

/-- 定理16.22 の有限合成。本文の任意の可換環と支持部分集合で、始点の face 単調性から
各項の `Basic.both` を構成し、逆縮約を含む列の両端で鎖ホモトピーを得る。 -/
def both (s : Series.{u,v,w} U W) (Λ : Type r) [CommRing Λ] (hu : U.FaceMono) (A : Set T) :
    Both (U.visible hu A) (W.visible (s.mono hu) A) Λ := by
  induction s with
  | nil => exact (Strong.ident _ Λ).both
  | cons d _ ih => exact (d.both Λ hu A).trans (ih (d.mono hu))

/-- 定理16.22 の `both` の計算規則。本文の支持部分系で空列の往復は恒等、ホモトピーは零。 -/
theorem both_nil (U : Support K T) (Λ : Type r) [CommRing Λ] (hu : U.FaceMono) (A : Set T) :
    (nil.{u,v,w} U).both Λ hu A = (Strong.ident (U.visible hu A) Λ).both := rfl

/-- 定理16.22 の `both` の計算規則。本文の始点の単調性から次の項の単調性を得て、
先頭と残りの列のホモトピーを `Both.trans` の順序で合成する。 -/
theorem both_cons (d : Basic.{u,v,w} U W) (s : Series.{u,v,w} W X)
    (Λ : Type r) [CommRing Λ] (hu : U.FaceMono) (A : Set T) :
    (cons d s).both Λ hu A = (d.both Λ hu A).trans (s.both Λ (d.mono hu) A) := rfl

/-- 定理16.22 の全次数の不変性。本文の可換環、始点の単調性、任意の支持部分集合で
列の逆向きの鎖写像を双対化して順方向の同型を得る。`simps` は両射を誘導射へ簡約する。 -/
@[simps! hom inv]
def cohomologyIso (s : Series.{u,v,w} U W) (Λ : Type r) [CommRing Λ]
    (hu : U.FaceMono) (A : Set T) (i : ℤ) :
    ((U.visible hu A).cochains Λ).homology i ≅
      ((W.visible (s.mono hu) A).cochains Λ).homology i :=
  (s.both Λ hu A).pullEquiv.toHomologyIso i

end Series
end SHIGURE.Diagnostic.Deformation
